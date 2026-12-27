"""Pirten via the official Codex CLI. Isolate papers, roles, versions and independent reviews."""
from contextlib import contextmanager, ExitStack
from contextvars import ContextVar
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

URL = 'https://api.pirten.com/v1'
MODEL = 'gpt-6.3-astra'
SHANGHAI = timezone(timedelta(hours=8))


def next_reset(now):
    tomorrow = datetime.fromtimestamp(now, SHANGHAI) + timedelta(days=1)
    return tomorrow.replace(hour=0, minute=0, second=0, microsecond=0).timestamp()


class RateLimited(RuntimeError):
    """Only keep a retry timestamp, never server text or authentication details."""
    def __init__(self, diagnostic, now=None):
        super().__init__('没有可用的模型渠道：Pirten HTTP 429')
        now = time.time() if now is None else now
        self.until = 0
        if re.search(r'daily (?:usage |spending |request )?(?:limit|quota)|今日.{0,8}(?:额度|上限)|每日额度', diagnostic, re.I):
            self.until = next_reset(now)
        match = re.search(r'retry[-_ ]after["\s:=]+(\d+|[a-z]{3}, [^"\r\n]{18,35}? GMT)', diagnostic, re.I)
        if match:
            value = match[1]
            try:
                until = now + int(value) if value.isdigit() else parsedate_to_datetime(value).timestamp()
                self.until = max(self.until, until)
            except (ValueError, TypeError, OverflowError):
                pass


class Backoff:
    """Each lane stops after two consecutive 429s. Share cooldowns via existing usage rows."""
    def __init__(self):
        self.streak = 0
        self.until = 0
        self.delay = 600

    def load(self, rows, now):
        for row in reversed(rows):
            retry_at = row.get('pirten_retry_at')
            if isinstance(retry_at, (int, float)):
                self.until = max(self.until, retry_at)
            if (row.get('calls') or {}).get('pirten'):
                break
            blocked = ((row.get('fails') or {}).get('pirten') or {}).get('HTTP 429 限流', 0)
            if blocked < 2:
                continue
            try:
                at = datetime.fromisoformat(row['at'].replace('Z', '+00:00')).timestamp()
            except (KeyError, ValueError, TypeError, AttributeError):
                continue
            if next_reset(at) <= now:
                break
            self.delay = min(3600, self.delay * 2)
            if not retry_at:  # existing rows from before explicit pause tracking
                self.until = max(self.until, min(at + self.delay, next_reset(at)))
        if self.until <= now:
            self.until = 0

    def limited(self, exc, now):
        self.streak += 1
        self.until = max(self.until, getattr(exc, 'until', 0))
        if self.streak >= 2:
            self.until = max(self.until, min(now + self.delay, next_reset(now)))
        return self.until

    def succeeded(self):
        self.streak = 0
        self.delay = 600


CONFIG = f'''model_provider = "pirten"
approval_policy = "never"
sandbox_mode = "read-only"
web_search = "disabled"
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


class Project:
    def __init__(self, path):
        self.path = path
        self.lock = threading.Lock()
        self.thread_id = None
        self.total_usage = {}
        self.failed = False


@contextmanager
def coding_batch():
    """Temporary Codex histories for a single batch. Only the same paper, version and role share a project."""
    with ExitStack() as cleanup:
        projects = {}
        lock = threading.Lock()

        def project(key):
            with lock:
                if key not in projects:
                    path = cleanup.enter_context(tempfile.TemporaryDirectory(prefix='pad-pirten-'))
                    projects[key] = Project(path)
                return projects[key]

        token = _batch.set(project)
        try:
            yield
        finally:
            _batch.reset(token)


def requested(role, paper, version):
    """显式点名、确有密钥、而且位于本轮正式编程上下文内。"""
    return bool(_batch.get() and paper and version and os.environ.get('PIRTEN_API_KEY')
                and os.environ.get('PIRTEN_LEAN_TOOLS') != '0'
                and os.environ.get('PIRTEN_PROJECT') == f'{role}:{paper}:{version}')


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


def permitted():
    active = _task.get()
    return bool(active and active[0] is _batch.get() and requested(*active[1]))


@contextmanager
def _workspace(model, timeout):
    factory, key, _ = _task.get()
    project = factory((*key, model))
    if not project.lock.acquire(timeout=max(0, timeout)):
        raise TimeoutError('Pirten 等待同一篇论文的检查结果超时')
    try:
        if project.failed:
            raise RuntimeError('没有可用的模型渠道：Pirten 编程会话已中断')
        yield project.path, project
    except BaseException:
        # 不重放可能已执行一半的操作，也不自动另开短会话。
        project.failed = True
        raise
    finally:
        project.lock.release()


# No repository checkout, personal Codex profile, other provider keys or GitHub tokens.
def complete(prompt, *, model, effort, timeout):
    if not re.fullmatch(r'gpt-[a-zA-Z0-9._-]+', model):
        raise ValueError('Pirten 模型名无效')
    if not os.environ.get('PIRTEN_API_KEY'):
        raise RuntimeError('没有可用的模型渠道：未配置 Pirten')
    if not permitted():
        raise RuntimeError('没有可用的模型渠道：Pirten 仅处理指定的 Lean 编程项目')
    started = time.monotonic()
    with _workspace(model, timeout) as (tmp, project):
        timeout -= time.monotonic() - started
        if timeout <= 0:
            raise TimeoutError('Pirten timeout')
        home = Path(tmp)
        work = home / 'work'
        work.mkdir(exist_ok=True)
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
        try:
            with pirten_lean.session(env, timeout, _task.get()[2], resume=bool(previous)) as (extra, tools):
                if not extra:
                    raise RuntimeError('没有可用的模型渠道：Pirten 未能连接 Lean 检查工具')
                (home / 'config.toml').write_text(CONFIG + extra, encoding='utf-8')
                r = subprocess.run(argv + ['-'], cwd=work, env=env, input=prompt, text=True,
                                   capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            raise TimeoutError('Pirten timeout') from None
        except OSError:
            raise RuntimeError('没有可用的模型渠道：Codex CLI 启动失败') from None
        usage = None
        thread = None
        errors = [r.stderr]
        for line in r.stdout.splitlines():
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if event.get('type') == 'thread.started':
                thread = event.get('thread_id')
            elif event.get('type') == 'turn.completed':
                usage = event.get('usage') or {}
            elif event.get('type') in ('error', 'turn.failed'):
                errors.append(line)
        if r.returncode or usage is None:
            # Never echo prompts, keys or raw CLI diagnostics into public results.
            status = re.search(r'\b(401|402|403|408|429|5\d\d)\b', '\n'.join(errors))
            if status and status[1] == '429':
                raise RateLimited('\n'.join(errors))
            reason = 'HTTP ' + status[1] if status else '调用失败'
            raise RuntimeError('没有可用的模型渠道：Pirten ' + reason)
        text = reply.read_text(encoding='utf-8').strip() if reply.exists() else ''
        if not text:
            raise ValueError('Pirten 空回复')
        totals = dict(prompt_tokens=usage.get('input_tokens'), completion_tokens=usage.get('output_tokens'))
        if not isinstance(thread, str) or not re.fullmatch(r'[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}', thread) or (previous and thread != previous):
            raise RuntimeError('没有可用的模型渠道：无法确认本次编程会话')
        project.thread_id = thread
        # Codex 的 turn.completed 在 resume 后返回会话累计用量。这里只计本轮增加的部分。
        for key, value in totals.items():
            if type(value) is int:
                before = project.total_usage.get(key, 0)
                totals[key] = value - before if value >= before else value
                project.total_usage[key] = value
        totals['resumed'] = bool(previous)
        if tools:
            totals['maxlean_tools'] = dict(tools)
        return text, totals
