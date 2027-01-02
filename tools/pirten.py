"""Pirten via the official Codex CLI. Isolate papers, roles, versions and independent reviews."""
from concurrent.futures import Future
from contextlib import contextmanager, ExitStack
from contextvars import ContextVar
import hashlib
import json
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
import os
from pathlib import Path
import re
import subprocess
import tempfile
import threading
import time
import pirten_lean
import pirten_quality
import pirten_resume
import pirten_session

URL = 'https://api.pirten.com/v1'
MODEL = 'gpt-6.3-astra'
WORK_SECONDS = 900
MIN_RESUME_SECONDS = 180
MAX_PROJECTS = 32  # 只定义客户端支持的上限。账号可用并发仍由平台决定。
SHANGHAI = timezone(timedelta(hours=8))


def next_reset(now):
    tomorrow = datetime.fromtimestamp(now, SHANGHAI) + timedelta(days=1)
    return tomorrow.replace(hour=0, minute=0, second=0, microsecond=0).timestamp()


class Deferred(RuntimeError):
    """未启动客户端，不计调用失败，也不影响其他论文的客户端。"""


class CheckedBeforeTimeout(TimeoutError):
    """只携带同一轮中已通过指定等价目标检查的候选，调用方仍须重新验算。"""
    def __init__(self, target, source):
        super().__init__('Pirten timeout')
        self.target, self.source = target, source


class ClientFailure(RuntimeError):
    """只保留错误类别，丢弃客户端日志、提示词和模型输出。"""
    def __init__(self, reason):
        super().__init__('没有可用的模型渠道：Pirten ' + reason)
        self.reason = reason


class CheckedBeforeDisconnect(ClientFailure):
    def __init__(self, reason, target, source):
        super().__init__(reason)
        self.target, self.source = target, source


CHECKPOINT_ERRORS = (CheckedBeforeTimeout, CheckedBeforeDisconnect)


def _failure_reason(returncode, diagnostic):
    if returncode < 0:
        return '客户端被终止'
    if re.search(r'stream (?:disconnected|closed)|connection reset|unexpected eof|broken pipe', diagnostic, re.I):
        return '连接中断'
    if re.search(r'context (?:window|length)|context_length_exceeded', diagnostic, re.I):
        return '上下文超限'
    if 'turn.failed' in diagnostic:
        return '编程轮次失败'
    return '客户端异常退出' if returncode else '缺少完成事件'


class RateLimited(RuntimeError):
    """只保留固定分类和最早可重试时间，不输出诊断正文或凭据。"""
    def __init__(self, diagnostic, now=None):
        super().__init__('没有可用的模型渠道：Pirten HTTP 429')
        now = time.time() if now is None else now
        self.until = 0
        self.category = 'unknown'
        if re.search(r'daily[ _-]+(?:(?:usage|spending|request)[ _-]+)?(?:limit|quota)|'
                     r'(?:今日|每日|当日).{0,8}(?:额度|上限|配额)', diagnostic, re.I):
            self.category = 'daily'
            self.until = next_reset(now)
        elif re.search(r'\bconcurren(?:cy|t)\b|并发(?:数|量|上限|限制|排队|已满)', diagnostic, re.I):
            self.category = 'concurrency'
        elif re.search(r'\b(?:rpm|tpm|(?:requests?|tokens?) per minute)\b|每分钟', diagnostic, re.I):
            self.category = 'minute'
        match = re.search(r'retry[-_ ]after["\s:=]+(\d+|[a-z]{3}, [^"\r\n]{18,35}? GMT)', diagnostic, re.I)
        if match:
            value = match[1]
            try:
                until = now + int(value) if value.isdigit() else parsedate_to_datetime(value).timestamp()
                self.until = max(self.until, until)
            except (ValueError, TypeError, OverflowError):
                pass


class Backoff:
    """首个 429 就跨批次退避。旧记录按产生时间推算，不能从每次读取时重新开始计时。"""
    INITIAL_DELAY = 600

    def __init__(self):
        self.until = 0
        self.delay = self.INITIAL_DELAY

    def load(self, rows, now):
        self.delay = self.INITIAL_DELAY
        for row in reversed(rows):
            retry_at = row.get('pirten_retry_at')
            if isinstance(retry_at, (int, float)):
                self.until = max(self.until, retry_at)
            if (row.get('calls') or {}).get('pirten'):
                break
            blocked = ((row.get('fails') or {}).get('pirten') or {}).get('HTTP 429 限流', 0)
            if type(blocked) is not int or blocked < 1:
                continue
            try:
                at = datetime.fromisoformat(row['at'].replace('Z', '+00:00')).timestamp()
            except (KeyError, ValueError, TypeError, AttributeError):
                continue
            if next_reset(at) <= now:
                break
            if not retry_at:  # existing rows from before explicit pause tracking
                wait = self.delay * 2 if blocked >= 2 else self.delay
                self.until = max(self.until, min(at + min(3600, wait), next_reset(at)))
            self.delay = min(3600, self.delay * 2)
        if self.until <= now:
            self.until = 0

    def limited(self, exc, now):
        requested = getattr(exc, 'until', 0)
        # 没有明确恢复时间时才使用本地退避。服务器指定的等待时间可以跨北京时间零点。
        self.until = max(self.until, requested if requested > now else min(now + self.delay, next_reset(now)))
        return self.until

    def succeeded(self):
        # 同批在途请求迟到的成功回执不能清掉其他请求已收到的限流指令。
        self.delay = self.INITIAL_DELAY


CONFIG = f'''model_provider = "pirten"
approvals_reviewer = "user"
approval_policy = "never"
sandbox_mode = "read-only"
web_search = "disabled"
model_context_window = 250000
model_auto_compact_token_limit = 250000
model_post_turn_compact_threshold_percent = 0
[features]
shell_tool = false
unified_exec = false
[agents]
enabled = false
[model_providers.pirten]
name = "Pirten"
base_url = "{URL}"
env_key = "PIRTEN_API_KEY"
wire_api = "responses"
request_max_retries = 0
stream_max_retries = 0
stream_idle_timeout_ms = 900000
'''

_batch = ContextVar('pirten_batch', default=None)
_task = ContextVar('pirten_task', default=None)
_series = ContextVar('pirten_proof_series', default=None)


class Project:
    def __init__(self, path):
        self.path = path
        self.lock = threading.Lock()
        self.thread_id = None
        self.total_usage = {}
        self.failed = False
        self.progress = pirten_session.Progress()
        self.sent = set()


def requested_projects():
    """单项目兼容原输入。并行只接受不同论文已冻结的等价证明，整组有误就停。"""
    raw = os.environ.get('PIRTEN_PROJECT', '')
    if not raw or len(raw) > 2048:
        return ()
    keys, papers = [], set()
    entries = raw.split(',')
    if len(entries) > MAX_PROJECTS:
        return ()
    for entry in entries:
        role, _, tail = entry.strip().partition(':')
        paper, _, version = tail.rpartition(':')
        if (role not in ('second', 'equiv', 'hunt') or not paper or not version or paper in papers
                or re.search(r'[\s*]', paper + version)):
            return ()
        if len(entries) > 1 and (role != 'equiv' or not re.fullmatch(r'v[1-9][0-9]*', version)
                                 or not re.fullmatch(r'(?:[0-9]{4}\.[0-9]{4,5}|[a-z-]+/[0-9]{7})', paper)):
            return ()
        keys.append((role, paper, version))
        papers.add(paper)
    return tuple(keys)


def _latest_single_429():
    """仅当最近一条 Pirten 运行是单路限流时，返回原始退避时间。"""
    try:
        rows = json.loads((Path(__file__).resolve().parents[1] / 'data/ai_usage.json').read_text())
        for row in reversed(rows):
            calls = row.get('calls', {})
            failures = row.get('fails', {}).get('pirten', {})
            if not (row.get('pirten_cli_peak') or failures or any(k.startswith('pirten') for k in calls)):
                continue
            if (row.get('pirten_cli_peak') == 1 and calls.get('pirten_cli_started') == 1
                    and failures == {'HTTP 429 限流': 1} and type(row.get('pirten_retry_at')) is int):
                return row['pirten_retry_at']
            break
    except (OSError, ValueError, AttributeError, TypeError):
        pass
    return None


def dispatch_mode():
    """在安装客户端、提供凭据前检查 GitHub 本次手动派发。只返回固定名称。"""
    env = os.environ
    projects = requested_projects()
    if (env.get('GITHUB_EVENT_NAME') != 'workflow_dispatch' or env.get('GITHUB_REF') != 'refs/heads/main'
            or env.get('GITHUB_RUN_ATTEMPT') != '1' or env.get('PIRTEN_SHARD') != '0'
            or env.get('PIRTEN_LEAN_TOOLS') == '0' or not projects):
        return ''
    enabled = env.get('PIRTEN_ENABLED')
    trial = env.get('PIRTEN_TRIAL', '0')
    recovery = env.get('PIRTEN_RECOVERY', '0')
    if recovery not in ('0', '1') or (recovery == '1' and trial != '1'):
        return ''
    prefix = 'observe-recovery' if recovery == '1' else 'observe-coding'
    if trial not in ('0', '1') or (trial == '1' and (
            env.get('PIRTEN_OBSERVE_ONLY') != '1' or env.get('PIRTEN_SLOTS') != '1'
            or len(projects) != 1 or not enabled)):
        return ''
    if enabled == 'project' and env.get('PIRTEN_OBSERVE_ONLY') != '1':
        return 'project'
    # 名单、运行序号、提交和判卷同时有效才能观察。重复论文由 requested_projects 排除。
    project = env['PIRTEN_PROJECT']
    run = env.get('GITHUB_RUN_NUMBER', '')
    sha = env.get('GITHUB_SHA', '')
    count = len(projects)
    budget = pirten_quality.plan(env.get('PIRTEN_QUALITY'), run, trial=enabled if trial == '1' else None,
                                 recovery=recovery == '1')
    if 'reviewed_429' in budget and _latest_single_429() != budget['reviewed_429']:
        return ''
    if (count not in pirten_quality.STAGES or count != slots()
            or env.get('PIRTEN_SLOTS', '1') not in {str(n) for n in pirten_quality.STAGES}
            or count > budget['limit']):
        return ''
    if (env.get('PIRTEN_OBSERVE_ONLY') == '1' and env.get('PIRTEN_LEAN_TOOLS') == '1'
            and env.get('GITHUB_ACTOR') and env['GITHUB_ACTOR'] == env.get('GITHUB_REPOSITORY_OWNER')
            and re.fullmatch(r'[1-9][0-9]*', run) and re.fullmatch(r'[0-9a-f]{40}', sha)
            and env.get('PIRTEN_CHECKOUT') == sha
            and all(re.fullmatch(pirten_quality.PROJECT, item) for item in project.split(','))
            and enabled == f'{prefix}:{run}:{sha}:{project}'):
        return 'observe'
    return ''


def slots():
    value = os.environ.get('PIRTEN_SLOTS', '').strip()
    if not re.fullmatch(r'[0-9]{1,3}', value):
        return 1
    return max(1, min(MAX_PROJECTS, int(value), len(requested_projects())))


class Batch:
    def __init__(self, cleanup):
        self.cleanup = cleanup
        self.projects = {}
        self.lock = threading.Lock()
        self.active = self.peak = self.starts = self.new_sessions = 0
        self.completed = self.admitted = 0
        self.reply_signal = Future()
        self.pause_new = False

    @contextmanager
    def admit(self, project):
        """多论文批次先跑一条。只在会话、完成事件和正文都核对后增加名额。"""
        with self.lock:
            if self.pause_new and not project.thread_id:
                raise Deferred('没有可用的模型渠道：本批有编程中断，暂缓开启新会话')
            if self.admitted >= min(slots(), 1 + self.completed):
                raise Deferred('没有可用的模型渠道：Pirten 正等待前一轮完整回复')
            self.admitted += 1
        complete = False
        try:
            yield
            complete = True
        except Deferred:
            raise
        except BaseException:
            with self.lock:
                self.pause_new = True
            raise
        finally:
            with self.lock:
                if complete:
                    self.completed += 1
                    signal, self.reply_signal = self.reply_signal, Future()
                self.admitted -= 1
            if complete:
                signal.set_result(None)

    def project(self, key):
        with self.lock:
            if key not in self.projects:
                if any(old[:3] == key[:3] for old in self.projects):
                    raise Deferred('没有可用的模型渠道：本项目已有其他模型的会话，禁止切换')
                path = self.cleanup.enter_context(tempfile.TemporaryDirectory(prefix='pad-pirten-'))
                self.projects[key] = Project(path)
            return self.projects[key]

    @contextmanager
    def running(self, project, target):
        # 只量官方客户端的重叠运行时间，不把等锁的任务或 MCP 请求算进去。
        with self.lock:
            # 准备检查工具期间，另一条客户端也可能刚断流。
            if not project.thread_id:
                if os.environ.get('PIRTEN_OBSERVE_ONLY') == '1' and dispatch_mode() != 'observe':
                    self.pause_new = True
                    raise Deferred('没有可用的模型渠道：观察授权或判卷记录已失效，暂停新会话')
                if self.pause_new:
                    raise Deferred('没有可用的模型渠道：本批有编程中断，暂缓开启新会话')
                # 名额只能用一次。一个客户端正常退出不代表平台已经判它合格。
                if self.new_sessions >= slots():
                    raise Deferred('没有可用的模型渠道：本批新会话名额已用完，等待平台判卷')
                self.new_sessions += 1
            project.progress.begin(target)
            self.starts += 1
            self.active += 1
            if self.active > self.peak:
                self.peak = self.active
                print(f'[pirten] 同时运行的编程客户端峰值 {self.peak}', flush=True)
        try:
            yield
        finally:
            with self.lock:
                self.active -= 1


def peak():
    batch = _batch.get()
    return batch.peak if batch else 0


def starts():
    batch = _batch.get()
    return batch.starts if batch else 0


def handoff(results):
    batch = _batch.get()
    if not batch:
        return ''
    with batch.lock:
        return pirten_session.handoff(batch.projects.items(), results)


def next_reply():
    """先订阅再查询名额，防止两者之间完成的回复丢失唤醒。只传信号，不带会话内容。"""
    batch = _batch.get()
    if batch:
        with batch.lock:
            return batch.reply_signal
    return None


def dispatch_slots(limit):
    """先在派发时限速，避免大量任务挤在客户端前。真正启动时还会再查。"""
    batch = _batch.get()
    if not batch or limit <= 1:
        return limit
    with batch.lock:
        return min(limit, 1 + batch.completed)


@contextmanager
def coding_batch():
    """Temporary Codex histories for a single batch. Only the same paper, version and role share a project."""
    with ExitStack() as cleanup:
        token = _batch.set(Batch(cleanup))
        try:
            yield
        finally:
            _batch.reset(token)


def requested(role, paper, version):
    """显式点名、确有密钥、而且位于本轮正式编程上下文内。"""
    return bool(_batch.get() and paper and version and os.environ.get('PIRTEN_API_KEY')
                and os.environ.get('PIRTEN_LEAN_TOOLS') != '0'
                and (role, paper, version) in requested_projects())


def coding_asks(asks, role, paper, version, *, target=None):
    """Scope the writer only. Neither the fidelity check nor a second vote inherits the conversation."""
    factory = _batch.get()
    if not factory or not paper or not version or role not in ('second', 'equiv', 'hunt'):
        return asks

    def bind(ask):
        def run(prompt):
            token = _task.set((factory, (role, paper, version), target if role == 'equiv' else None))
            try:
                return ask(prompt)
            finally:
                _task.reset(token)
        return run
    return [bind(ask) for ask in asks]


@contextmanager
def proof_series(key=None, targets=()):
    """巡检默认不为单条等价题新开会话。只授权当前工作线程刚预检过的同篇未解目标。"""
    token = _series.set((key, frozenset(targets)))
    try:
        yield
    finally:
        _series.reset(token)


def _has_history(active):
    batch, key, _ = active
    with batch.lock:
        return any(p.thread_id for k, p in batch.projects.items() if k[:3] == key)


def needs_followup_time():
    active = _task.get()
    return (active is not None and active[1][0] == 'equiv' and _series.get() is not None
            and not _has_history(active))


def permitted():
    active = _task.get()
    if not active or active[0] is not _batch.get() or not requested(*active[1]):
        return False
    series = _series.get()
    if series is not None and active[1][0] == 'equiv':
        # 同一版本后续即使只剩一条也能接续。没有两份冻结稿的任务永远不能借用会话。
        key, targets = series
        eligible = key == active[1] and len(targets) >= 2 and active[2] in targets
        return bool(active[2] and (eligible or _has_history(active)))
    # 同一篇可能还有本轮刚生成的草稿。并行项目只给能逐条核验的已入库双稿开会话。
    return bool(active[2]) or len(requested_projects()) == 1


def proof_target():
    return _task.get()[2] if permitted() else None


@contextmanager
def _workspace(model, timeout):
    factory, key, _ = _task.get()
    project = factory.project((*key, model))
    if not project.lock.acquire(timeout=max(0, timeout)):
        raise TimeoutError('Pirten 等待同一篇论文的检查结果超时')
    try:
        if project.failed:
            raise Deferred('没有可用的模型渠道：Pirten 编程会话已中断')
        if project.progress.at_boundary():
            raise Deferred('没有可用的模型渠道：会话到达交接点，请先核对 HANDOFF.md')
        if len(requested_projects()) > 1:
            with factory.admit(project):
                yield project.path, project
        else:
            yield project.path, project
    except Deferred:
        raise
    except BaseException as exc:
        # 不重放可能已执行一半的操作，也不自动另开短会话。
        project.failed = True
        project.progress.status = ('收到 429，已停发' if isinstance(exc, RateLimited)
                                   else '客户端超时' if isinstance(exc, TimeoutError) else '客户端中断')
        raise
    finally:
        project.lock.release()


def _continue_input(project, target, prompt, result, reply, deadline):
    """只给仍在本轮运行的同一份冻结稿续做。先前必须已有一次完整、确认过身份的回复。"""
    progress = project.progress
    if (os.environ.get('PIRTEN_TRIAL', '0') != '0'
            or os.environ.get('PIRTEN_RESUME_ON_DISCONNECT') != '1' or len(requested_projects()) != 1
            or not target or not project.thread_id or progress.continued or not progress.completed
            or (reply.exists() and reply.stat().st_size)):
        return None
    point = pirten_resume.resume_point(project.path, project.thread_id, prompt, result)
    if not point:
        return None
    steps, used = point
    progress.steps += steps
    progress.context = max(progress.context, used)
    left = int(deadline - time.monotonic())
    if progress.at_boundary() or left < MIN_RESUME_SECONDS:
        return None
    return (f'The connection broke during the unfinished proof for {target}. Continue that exact task '
            f'in this thread from its recorded tool results. At most {left} seconds remain. '
            'Do not repeat completed work or start another task. If the state is incomplete, stop '
            'and report what is missing. Otherwise finish in the original format.')


# No repository checkout, personal Codex profile, other provider keys or GitHub tokens.
def complete(prompt, *, model, effort, timeout):
    if not re.fullmatch(r'gpt-[a-zA-Z0-9._-]+', model):
        raise ValueError('Pirten 模型名无效')
    if not os.environ.get('PIRTEN_API_KEY'):
        raise RuntimeError('没有可用的模型渠道：未配置 Pirten')
    if not permitted():
        raise RuntimeError('没有可用的模型渠道：Pirten 仅处理指定的 Lean 编程项目')
    started = time.monotonic()
    deadline = started + timeout
    continued = False
    with _workspace(model, timeout) as (tmp, project):
        timeout -= time.monotonic() - started
        if timeout <= 0:
            raise TimeoutError('Pirten timeout')
        home = Path(tmp)
        work = home / 'work'
        work.mkdir(exist_ok=True)
        (work / 'AGENTS.md').write_text(pirten_session.INSTRUCTIONS, encoding='utf-8')
        env = {k: os.environ[k] for k in ('PATH', 'LANG', 'HTTPS_PROXY', 'HTTP_PROXY', 'NO_PROXY',
                                          'PIRTEN_API_KEY') if k in os.environ}
        env.update(HOME=tmp, CODEX_HOME=tmp)
        reply = home / 'reply'
        reply.unlink(missing_ok=True)
        previous = project.thread_id
        argv = ['codex', 'exec']
        if previous:
            argv.append('resume')
        else:
            argv.extend(['--sandbox', 'read-only'])
        argv.extend(['--skip-git-repo-check', '--model', model, '--json', '--output-last-message', str(reply)])
        if effort in ('low', 'medium', 'high', 'xhigh'):
            argv.extend(['--effort', effort])
        if previous:
            argv.append(previous)
        target, checked = proof_target(), []
        # 必须先于加时间提示做比较。只有同一目标、相同正文才拦截，不影响真实诊断后的修复。
        signature = (target, hashlib.sha256(prompt.encode()).digest())
        if signature in project.sent:
            raise Deferred('没有可用的模型渠道：本项目已发过相同任务，请核对已有结果')
        setup = time.monotonic()
        try:
            with pirten_lean.session(env, timeout, target, resume=bool(previous),
                                     on_verified=checked.append) as (extra, tools):
                if not extra:
                    raise Deferred('没有可用的模型渠道：Pirten 未能连接 Lean 检查工具')
                timeout -= time.monotonic() - setup
                if timeout <= 0:
                    raise Deferred('没有可用的模型渠道：检查准备期间本轮时间已到')
                if target:
                    prompt = ('Aim to finish in the first %d seconds. The hard stop is %d seconds from now. '
                              'Use equiv_check on this exact pair early. Check the remaining seconds and checks '
                              'after each tool result. The verdict and budget are in the same JSON object. '
                              'If verdict is passed, return the same code immediately. If unavailable, '
                              'return the best complete candidate for independent verification. '
                              'When time is short, finish the current reply without attempting a new approach. '
                              'Never claim unverified success or weaken either statement.\n\n'
                              % (min(WORK_SECONDS, int(timeout * 0.8)), int(timeout))) + prompt
                (home / 'config.toml').write_text(CONFIG + extra, encoding='utf-8')
                with _batch.get().running(project, target):
                    project.sent.add(signature)
                    r = subprocess.run(argv + ['-'], cwd=work, env=env, input=prompt, text=True,
                                       capture_output=True, timeout=timeout)
                if r.returncode and not checked:
                    follow = _continue_input(project, target, prompt, r, reply, deadline)
                    remaining = deadline - time.monotonic()
                    if follow and not checked and remaining >= MIN_RESUME_SECONDS:
                        # argv 已含 resume 和核对过的 UUID。沿用工具连接、缓存和剩余预算。
                        reply.unlink(missing_ok=True)
                        with _batch.get().running(project, target):
                            project.progress.continued = continued = True
                            r = subprocess.run(argv + ['-'], cwd=work, env=env, input=follow, text=True,
                                               capture_output=True, timeout=remaining)
        except subprocess.TimeoutExpired:
            if target and checked:
                raise CheckedBeforeTimeout(target, checked[-1]) from None
            raise TimeoutError('Pirten timeout') from None
        except OSError:
            raise RuntimeError('没有可用的模型渠道：Codex CLI 启动失败') from None
        usage = None
        thread = None
        conflicting_thread = False
        steps = 0
        errors = [r.stderr]
        for line in r.stdout.splitlines():
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if not isinstance(event, dict):
                continue
            if event.get('type') == 'thread.started':
                if thread is not None and event.get('thread_id') != thread:
                    conflicting_thread = True
                thread = event.get('thread_id')
            elif event.get('type') == 'turn.completed':
                usage = event.get('usage') or {}
            elif event.get('type') == 'item.completed' and isinstance(event.get('item'), dict):
                if event['item'].get('type') in ('agent_message', 'mcp_tool_call', 'command_execution',
                                                 'file_change', 'dynamic_tool_call'):
                    steps += 1
            elif event.get('type') in ('error', 'turn.failed'):
                errors.append(line)
        same_thread = (isinstance(thread, str) and not conflicting_thread
                       and re.fullmatch(r'[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}', thread)
                       and (not previous or thread == previous))
        if r.returncode or usage is None or len(errors) > 1 or re.search(
                r'\b(?:HTTP(?:/\d(?:\.\d)?)?\s+429|status[:= ]+429|429 Too Many Requests)\b', r.stderr, re.I):
            # Never echo prompts, keys or raw CLI diagnostics into public results.
            diagnostic = '\n'.join(errors)
            codes = re.findall(r'\b([45]\d\d)\b', diagnostic)
            if '429' in codes:
                raise RateLimited(diagnostic)
            blocked = next((code for code in ('401', '402', '403') if code in codes), None)
            blocked = blocked or next((c for c in codes if c.startswith('4') and c != '408'), None)
            if blocked:
                raise ClientFailure('HTTP ' + blocked)
            reason = 'HTTP ' + codes[0] if codes else _failure_reason(r.returncode, diagnostic)
            if target and checked and same_thread:
                raise CheckedBeforeDisconnect(reason, target, checked[-1])
            raise ClientFailure(reason)
        if not same_thread:
            raise RuntimeError('没有可用的模型渠道：无法确认本次编程会话')
        text = reply.read_text(encoding='utf-8').strip() if reply.exists() else ''
        if not text:
            if target and checked:
                raise CheckedBeforeDisconnect('空回复', target, checked[-1])
            raise ValueError('Pirten 空回复')
        totals = dict(prompt_tokens=usage.get('input_tokens'), completion_tokens=usage.get('output_tokens'))
        project.progress.finish(home, steps, usage)
        project.thread_id = thread
        # Codex 的 turn.completed 在 resume 后返回会话累计用量。这里只计本轮增加的部分。
        for key, value in totals.items():
            if type(value) is int:
                before = project.total_usage.get(key, 0)
                totals[key] = value - before if value >= before else value
                project.total_usage[key] = value
        totals['resumed'] = bool(previous)
        if continued:
            totals['continued'] = True
        if tools:
            totals['maxlean_tools'] = dict(tools)
        return text, totals
