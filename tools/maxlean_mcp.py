#!/usr/bin/env python3
"""MaxLean Cloud MCP 零依赖 Python 3 客户端，供投稿预检、审计台 AI 和可选校验后端使用。

协议与公网网关约定（RFC v14.1 / Streamable HTTP + SSE，protocolVersion 2025-03-26）：
- 端点：默认 https://www.u4249854.nyat.app:11392/mcp（MAXLEAN_MCP_URL 可覆盖）；
- 认证：开放网关免密钥，私有网关可用 Authorization: Bearer <MAXLEAN_API_KEY>；
- 租户隔离：X-MaxLean-User: <MAXLEAN_USER>（默认 desk-ai，多分片自动附 -s0/-f0 后缀，1–32 字符）；
- 公网安全限制：禁止 host_path / base_dir / dest_path / export / sync；timeout_ms 与 budget_ms 限 <= 60000；
  单请求 <= 2 MiB；全令牌 120 req/min、10 并发 POST。客户端按分片自动分摊并发与 RPM 预算，遇 429/503 冷却并快速回退；
- 会话复用：通过 MaxLeanSession（with client.session(...)）打开一次 lean_workspace，多轮增量 edits 复用 MEM_SNAP_V1，
  整个任务结束后统一 close 一次。

命令行快速自检：
  python3 tools/maxlean_mcp.py health
  python3 tools/maxlean_mcp.py smoke
  python3 tools/maxlean_mcp.py search Real.exp_add
  python3 tools/maxlean_mcp.py call lean_search '{"queries":["sq_nonneg"],"mode":"api_card","compact":true}'
"""
import collections
import contextlib
import functools
import json
import os
import re
import sqlite3
import ssl
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

DEFAULT_MCP_URL = 'https://www.u4249854.nyat.app:11392/mcp'
DEFAULT_USER = 'desk-ai'
PROTOCOL_VERSION = '2025-03-26'
CLIENT_INFO = {'name': 'paper-audit-desk-ai', 'version': '1.0'}

# 公网网关明确禁止的本机路径参数与 workspace 动作（客户端提前拦截，绝不触发 -32602）
FORBIDDEN_PUBLIC_KEYS = frozenset({
    'host_path', 'base_dir', 'dest_path', 'export_path',
    'extra_lean_paths', 'host_dir', 'local_path',
})
FORBIDDEN_PUBLIC_WS_ACTIONS = frozenset({'export', 'sync'})

MAX_PAYLOAD_BYTES = 1_900_000   # 网关上限 2 MiB，留出封装余量
MAX_TIMEOUT_MS = 60_000
MIN_TIMEOUT_MS = 100
MAX_PUBLIC_CONCURRENCY = 10
MAX_PUBLIC_RPM = 120
MAX_SEARCH_BATCH = 20

_UNKNOWN_IDENT_RE = re.compile(
    r"(?:unknown identifier|unknown constant|unknown declaration|unknown tactic|invalid field)\s+['`‘]([^'`’\s]+)['`’]|"
    r"the environment does not contain\s+['`‘]([^'`’\s]+)['`’]|"
    r"is not a field of structure\s+['`‘]([^'`’\s]+)['`’]",
    re.I,
)
_SYNTH_INST_RE = re.compile(
    r'failed to synthesize(?:\s+instance)?(?:\s+of\s+type\s+class)?\s*:?\s*\n?\s*([^\n]{3,140})',
    re.I,
)


class MaxLeanError(RuntimeError):
    """MaxLean MCP 调用异常基类。"""


class MaxLeanAuthError(MaxLeanError):
    """401/403 认证或权限错误（整轮熔断并记进 auth_errors）。"""


class MaxLeanRateLimitError(MaxLeanError):
    """429/503 或本地配额耗尽（冷却并允许调用方无阻塞回退）。"""

    def __init__(self, message, retry_after=0):
        super().__init__(message)
        self.retry_after = retry_after


def is_local_url(url):
    host = (urllib.parse.urlparse(url).hostname or '').lower()
    return host in ('127.0.0.1', 'localhost', '::1')


def configured():
    """是否已配置 MaxLean MCP（未设任何 MAXLEAN_* 环境变量时返回 False，避免本地/单测误连公网）。"""
    flag = os.environ.get('MAXLEAN_ENABLED', '').strip().lower()
    if flag in ('0', 'false', 'no', 'off'):
        return False
    if flag in ('1', 'true', 'yes', 'on'):
        return True
    if os.environ.get('MAXLEAN_API_KEY', '').strip():
        return True
    if os.environ.get('MAXLEAN_MCP_URL', '').strip():
        return True
    return False


def _sanitize_user(name, suffix=''):
    raw = (name or DEFAULT_USER).strip()
    if suffix:
        keep = max(1, 32 - len(suffix))
        raw = raw[:keep] + suffix
    return raw[:32]


def _clamp_int(val, lo, hi):
    try:
        n = int(val)
    except (TypeError, ValueError):
        return lo
    return max(lo, min(hi, n))


def sanitize_tool_args(tool_name, arguments, remote=True):
    """校验并裁剪工具参数，严格遵守公网网关安全策略与资源钳制。"""
    args = dict(arguments or {})
    if not remote:
        return args
    bad = sorted(k for k in args if k in FORBIDDEN_PUBLIC_KEYS)
    if bad:
        raise ValueError(f'公网 MaxLean 网关禁止传入本机路径参数：{", ".join(bad)}')
    if tool_name == 'lean_workspace' and str(args.get('action') or '') in FORBIDDEN_PUBLIC_WS_ACTIONS:
        raise ValueError(f'公网 MaxLean 网关禁止 lean_workspace(action={args.get("action")!r})')
    if 'timeout_ms' in args and args['timeout_ms'] is not None:
        args['timeout_ms'] = _clamp_int(args['timeout_ms'], MIN_TIMEOUT_MS, MAX_TIMEOUT_MS)
    if 'budget_ms' in args and args['budget_ms'] is not None:
        args['budget_ms'] = _clamp_int(args['budget_ms'], MIN_TIMEOUT_MS, MAX_TIMEOUT_MS)
    if tool_name == 'lean_workspace' and 'workers' in args and args['workers'] is not None:
        args['workers'] = _clamp_int(args['workers'], 1, 2)
    if tool_name == 'lean_swarm' and isinstance(args.get('lemmas'), list) and len(args['lemmas']) > 32:
        args['lemmas'] = args['lemmas'][:32]
    if tool_name == 'lean_search' and isinstance(args.get('queries'), list) and len(args['queries']) > MAX_SEARCH_BATCH:
        args['queries'] = args['queries'][:MAX_SEARCH_BATCH]
    return args


def parse_mcp_body(raw_text):
    """兼容 JSON 与 SSE (text/event-stream) 响应体，返回最后一条合法 JSON-RPC 消息。"""
    text = (raw_text or '').strip()
    if not text:
        raise ValueError('MaxLean MCP 返回空响应')
    if text.startswith('{'):
        return json.loads(text)
    if text.startswith('data:') or '\ndata:' in text:
        parsed = []
        for ln in text.splitlines():
            if ln.startswith('data:'):
                chunk = ln[5:].strip()
                if not chunk or chunk == '[DONE]':
                    continue
                try:
                    obj = json.loads(chunk)
                    if isinstance(obj, dict):
                        parsed.append(obj)
                except ValueError:
                    continue
        for obj in reversed(parsed):
            if 'result' in obj or 'error' in obj:
                return obj
        if parsed:
            return parsed[-1]
    return json.loads(text)


def unwrap_tool_result(body):
    """解包 JSON-RPC tools/call 返回：保留错误、解析 content[0].text 里的 JSON。"""
    if not isinstance(body, dict):
        return {'raw': body}
    if 'error' in body:
        err = body['error']
        msg = err.get('message', str(err)) if isinstance(err, dict) else str(err)
        code = err.get('code') if isinstance(err, dict) else None
        raise MaxLeanError(f'JSON-RPC {code}: {msg}' if code is not None else msg)
    res = body.get('result') or {}
    if not isinstance(res, dict):
        return {'raw': res}
    is_error = bool(res.get('isError'))
    structured = res.get('structuredContent')
    if isinstance(structured, dict):
        out = dict(structured)
        if is_error:
            out.setdefault('is_error', True)
        return out
    content = res.get('content')
    if isinstance(content, list) and content:
        texts = [c.get('text') for c in content if isinstance(c, dict) and isinstance(c.get('text'), str)]
        if texts:
            joined = '\n'.join(texts).strip()
            try:
                parsed = json.loads(joined)
                if isinstance(parsed, dict):
                    if is_error:
                        parsed.setdefault('is_error', True)
                    return parsed
                return {'value': parsed, **({'is_error': True} if is_error else {})}
            except ValueError:
                return {'text': joined, **({'is_error': True} if is_error else {})}
    if is_error:
        res = dict(res, is_error=True)
    return res


def extract_session_id(res):
    if isinstance(res, dict):
        sid = res.get('session_id') or res.get('id')
        if isinstance(sid, str) and sid.strip():
            return sid.strip()
    return ''


def extract_read_text(res):
    """从 lean_workspace(action='read') 结果里取出完整源码文本。"""
    if isinstance(res, str):
        return res
    if not isinstance(res, dict):
        return ''
    for key in ('content', 'code', 'source', 'text'):
        val = res.get(key)
        if isinstance(val, str):
            return val
    lines = res.get('lines')
    if isinstance(lines, list):
        return '\n'.join(str(x) for x in lines)
    return ''


def extract_try_proof(res):
    """从 lean_try(mode='solve'|'hammer'|'candidates'|'repair'|'verify_sketch') 提取命中的 tactic 或完整源码。
    返回 dict(solved, committed, tactic, code)。"""
    if not isinstance(res, dict) or res.get('is_error'):
        return dict(solved=False, committed=False, tactic='', code='')
    status = str(res.get('status') or '').lower()
    committed = bool(res.get('committed') or res.get('auto_committed') or res.get('applied'))
    tactic = ''
    for k in ('proof_script', 'tactic', 'winning_tactic', 'proof', 'winner', 'script', 'best_tactic', 'replacement'):
        v = res.get(k)
        if isinstance(v, str) and v.strip():
            tactic = v.strip()
            break
    code = ''
    for k in ('code', 'patched_code', 'updated_code', 'fixed_code', 'minified_code'):
        v = res.get(k)
        if isinstance(v, str) and v.strip():
            code = v
            break
    bad_status = (
        status in ('error', 'failed', 'timeout')
        or any(k in status for k in ('disprov', 'falsif', 'counterexample', 'vacuous'))
    )
    solved = (not bad_status) and bool(
        res.get('solved') is True
        or res.get('ok') is True
        or res.get('repaired') is True
        or status in ('ok', 'solved', 'proved', 'repaired', 'verified')
        or committed
        or bool(tactic)
    )
    return dict(solved=solved, committed=committed, tactic=tactic, code=code)


_DISPROVE_HIT_STATUSES = frozenset({
    'disproved', 'falsified', 'counterexample', 'counterexample_found',
    'vacuous', 'vacuous_hypotheses', 'contradiction', 'contradiction_found',
})


def extract_disprove(res):
    """从 lean_try(mode='disprove'|'solve'|'verify_sketch') 提取反例/空洞假设说明；没有则返回空串。"""
    if not isinstance(res, dict) or res.get('is_error'):
        return ''
    status = str(res.get('status') or '').lower().strip()
    if status.startswith(('no_', 'not_', 'un')) or status in ('none', 'ok', 'solved', 'proved', 'failed', 'error', 'timeout', 'inconclusive'):
        return ''
    sub = res.get('disprove') if isinstance(res.get('disprove'), dict) else {}
    sub_status = str(sub.get('status') or '').lower().strip()
    hit = bool(
        status in _DISPROVE_HIT_STATUSES
        or sub_status in _DISPROVE_HIT_STATUSES
        or res.get('disproved') is True
        or res.get('falsified') is True
        or sub.get('disproved') is True
        or sub.get('falsified') is True
        or res.get('counterexample')
        or sub.get('counterexample')
        or res.get('witness')
        or res.get('witnesses')
        or sub.get('witness')
        or sub.get('witnesses')
        or res.get('vacuous') is True
    )
    if not hit:
        return ''
    parts = []
    for src in (res, sub):
        for k in ('summary', 'counterexample', 'witnesses', 'witness', 'issue', 'message', 'reason', 'detail', 'assignment', 'cex'):
            v = src.get(k)
            if v:
                if isinstance(v, list):
                    s = ', '.join(str(x).strip() for x in v if str(x).strip())
                elif isinstance(v, dict):
                    s = json.dumps(v, ensure_ascii=False)
                else:
                    s = str(v)
                s = ' '.join(s.split()).strip()
                if s and not any(s in p for p in parts):
                    parts.append(s[:400])
    if res.get('vacuous') is True and not parts:
        parts.append('vacuous / contradictory hypotheses detected')
    return '; '.join(parts)[:600] or 'counterexample detected by MaxLean disprover'


def extract_error_identifiers(errors, limit=8):
    """从 Lean 报错中提取未找到的标识符/常量名与缺失的 typeclass 实例，供批量 lean_search 查证。"""
    idents, insts = [], []
    seen_i, seen_t = set(), set()
    for err in errors or ():
        msg = err.get('message', '') if isinstance(err, dict) else str(err or '')
        for m in _UNKNOWN_IDENT_RE.finditer(msg):
            raw = next((g for g in m.groups() if g), '')
            name = raw.strip('.,:;()[]{}')
            if name and name not in seen_i and len(idents) < limit:
                seen_i.add(name)
                idents.append(name)
        for m in _SYNTH_INST_RE.finditer(msg):
            inst = ' '.join(m.group(1).split()).strip()
            if inst and inst not in seen_t and len(insts) < 2:
                seen_t.add(inst)
                insts.append(inst)
    return idents, insts


def format_diagnostics(check_res, max_errors=6, max_goals=4):
    """把 MaxLean lean_check 的结构化 errors / goals / statement_lint 整理成精简、可直接喂给 LLM 的行列表。"""
    if not isinstance(check_res, dict):
        return []
    lines = []
    for e in (check_res.get('errors') or [])[:max_errors]:
        if not isinstance(e, dict):
            lines.append(str(e)[:400])
            continue
        loc = f"L{e['line']}" + (f":{e['col']}" if e.get('col') else '') if e.get('line') else ''
        kind = f"[{e['kind']}] " if e.get('kind') else ''
        msg = ' '.join(str(e.get('message') or '').split())[:320]
        row = f'{loc} {kind}{msg}'.strip()
        if e.get('fix_hint'):
            row += f" | hint: {' '.join(str(e['fix_hint']).split())[:200]}"
        elif isinstance(e.get('repair_suggestions'), list) and e['repair_suggestions']:
            sug = '; '.join(str(x)[:100] for x in e['repair_suggestions'][:2])
            row += f' | try: {sug}'
        lines.append(row[:500])
    goals = check_res.get('goals') or []
    if goals:
        lines.append('Current open Lean tactic goals:')
        for g in goals[:max_goals]:
            if not isinstance(g, dict):
                continue
            head = f"- {g.get('decl') or 'goal'}" + (f" (L{g['line']})" if g.get('line') else '')
            hyps = g.get('hyps') or []
            if isinstance(hyps, list):
                hyps_s = '; '.join(str(h).strip() for h in hyps[:10])
            else:
                hyps_s = str(hyps).strip()
            target = str(g.get('target') or '').strip()
            body = f'{head}: {hyps_s} ⊢ {target}' if hyps_s else f'{head}: ⊢ {target}'
            lines.append(body[:450])
    return lines


def format_statement_lints(check_res, limit=6):
    """把 lean_check(audit_ci_lint=True) 的 statement_lint 转成简洁告警行列表。"""
    if not isinstance(check_res, dict):
        return []
    lints = check_res.get('statement_lint') or []
    out = []
    for item in lints[:limit]:
        if isinstance(item, dict):
            code = item.get('code') or item.get('rule') or item.get('kind') or 'lint'
            loc = f"L{item['line']} " if item.get('line') else ''
            msg = ' '.join(str(item.get('message') or item.get('detail') or item.get('summary') or '').split())
            if msg:
                out.append(f'[{code}] {loc}{msg}'[:300])
        elif item:
            out.append(' '.join(str(item).split())[:300])
    return out


def format_search_hints(search_res, limit=8):
    """把 lean_search（batch 或单次）的结果压缩为 Mathlib 4.36.0 签名提示行。"""
    if not isinstance(search_res, dict):
        return []
    lines = []
    batch = search_res.get('batch')
    if isinstance(batch, list):
        for item in batch:
            if not isinstance(item, dict):
                continue
            q = str(item.get('query') or '')
            if item.get('found') is True and item.get('name'):
                mod = f" ({item['module']})" if item.get('module') else ''
                sig = ' '.join(str(item.get('sig') or item.get('type') or '').split())[:220]
                alias = f' (for `{q}`)' if q and item.get('resolved_from') == 'fuzzy_fallback' and item['name'] != q else ''
                lines.append(f"- `{item['name']}`{alias}{mod}: {sig}" if sig else f"- `{item['name']}`{alias}{mod}")
            elif isinstance(item.get('hits') or item.get('results'), list):
                hits = item.get('hits') or item.get('results')
                for h in hits[:2]:
                    if isinstance(h, dict) and h.get('name'):
                        sig = ' '.join(str(h.get('sig') or h.get('type') or '').split())[:200]
                        lines.append(f"- `{h['name']}`: {sig}" if sig else f"- `{h['name']}`")
            elif item.get('found') is False:
                near = item.get('nearest') or []
                if near:
                    names = []
                    for n in near[:3]:
                        if isinstance(n, dict):
                            nm = n.get('name') or ''
                            sg = ' '.join(str(n.get('sig') or n.get('type') or '').split())[:120]
                            names.append(f'`{nm}` ({sg})' if sg else f'`{nm}`')
                        elif n:
                            names.append(f'`{n}`')
                    if names:
                        lines.append(f'- `{q}` not found in Mathlib 4.36.0; nearest: ' + ', '.join(names))
            if len(lines) >= limit:
                break
        return lines[:limit]
    hits = search_res.get('hits') or search_res.get('results') or search_res.get('declarations') or []
    if isinstance(hits, list):
        for h in hits[:limit]:
            if isinstance(h, dict) and h.get('name'):
                sig = ' '.join(str(h.get('sig') or h.get('type') or '').split())[:220]
                lines.append(f"- `{h['name']}`: {sig}" if sig else f"- `{h['name']}`")
    return lines[:limit]


@functools.lru_cache(maxsize=1)
def _mac_tls_context():
    """uv 的 Python 用 OpenSSL，未必能读到 macOS 已信任的新根证书。只补系统根，不信任服务端自报的证书。"""
    ctx = ssl.create_default_context()
    try:
        roots = subprocess.check_output(
            ['/usr/bin/security', 'find-certificate', '-a', '-p',
             '/System/Library/Keychains/SystemRootCertificates.keychain'],
            timeout=5, stderr=subprocess.DEVNULL)
        ctx.load_verify_locations(cadata=roots.decode('ascii'))
    except (OSError, subprocess.SubprocessError, ValueError):
        pass  # 取不到就沿用 Python 原来的信任链，证书和主机名仍必须通过校验。
    return ctx


class MaxLeanClient:
    """线程安全的 MaxLean Cloud MCP 客户端（含 Mcp-Session-Id 复用、并发闸门、RPM 限速与熔断）。"""

    def __init__(self, url=None, api_key=None, user=None, concurrency=None, rpm=None, timeout=None, transport=None):
        self.url = (url if url is not None else os.environ.get('MAXLEAN_MCP_URL') or DEFAULT_MCP_URL).rstrip('/')
        self.api_key = (api_key if api_key is not None else os.environ.get('MAXLEAN_API_KEY') or '').strip()
        self.user = _sanitize_user(user if user is not None else os.environ.get('MAXLEAN_USER') or DEFAULT_USER)
        self.remote = not is_local_url(self.url)
        env_conc = os.environ.get('MAXLEAN_CONCURRENCY', '').strip()
        conc = concurrency if concurrency is not None else (int(env_conc) if env_conc.isdigit() else 2)
        self.concurrency = _clamp_int(conc, 1, MAX_PUBLIC_CONCURRENCY if self.remote else 16)
        env_rpm = os.environ.get('MAXLEAN_RPM', '').strip()
        rpm_val = rpm if rpm is not None else (int(env_rpm) if env_rpm.isdigit() else 60)
        self.rpm = _clamp_int(rpm_val, 1, MAX_PUBLIC_RPM if self.remote else 600)
        env_to = os.environ.get('MAXLEAN_TIMEOUT', '').strip()
        self.timeout = float(timeout if timeout is not None else (float(env_to) if env_to else 65.0))
        self._transport = transport   # 测试注入点: fn(url, data_bytes, headers, timeout) -> (status, headers_dict, body_str)

        self._lock = threading.Lock()
        self._init_lock = threading.Lock()
        self._sem = threading.BoundedSemaphore(self.concurrency)
        self._req_times = collections.deque()
        self._sid = None
        self._req_id = 0
        self._dead = False
        self._auth_error = ''
        self._cooldown_until = 0.0
        self._consec_errors = 0
        self._stats = {}

    def configure_limits(self, concurrency=None, rpm=None, user=None):
        with self._lock:
            if concurrency is not None:
                self.concurrency = _clamp_int(concurrency, 1, MAX_PUBLIC_CONCURRENCY if self.remote else 16)
                self._sem = threading.BoundedSemaphore(self.concurrency)
            if rpm is not None:
                self.rpm = _clamp_int(rpm, 1, MAX_PUBLIC_RPM if self.remote else 600)
            if user is not None:
                new_user = _sanitize_user(user)
                if new_user != self.user:
                    self.user = new_user
                    self._sid = None   # 换用户名必须重新 initialize 绑定新租户会话

    def reset(self):
        with self._lock:
            self._sid = None
            self._dead = False
            self._auth_error = ''
            self._cooldown_until = 0.0
            self._consec_errors = 0
            self._req_times.clear()
            self._stats.clear()

    def _bump(self, key, n=1):
        with self._lock:
            self._stats[key] = self._stats.get(key, 0) + n

    def stats(self):
        with self._lock:
            return dict(self._stats)

    def auth_error(self):
        with self._lock:
            return self._auth_error

    def is_available(self):
        """当前客户端是否可发请求（未熔断、未在冷却期；支持有 Bearer key 或 auth_mode=open 的远端/本地网关）。"""
        with self._lock:
            if self._dead:
                return False
            if self._cooldown_until > time.time():
                return False
        return True

    def _request_url(self):
        if self.user and not all(33 <= ord(c) <= 126 for c in self.user):
            sep = '&' if '?' in self.url else '?'
            return f'{self.url}{sep}user={urllib.parse.quote(self.user)}'
        return self.url

    def _headers(self, sid=None):
        hdrs = {
            'Content-Type': 'application/json',
            'Accept': 'application/json, text/event-stream',
            'User-Agent': 'paper-audit-desk-ai',
        }
        if self.api_key:
            hdrs['Authorization'] = f'Bearer {self.api_key}'
        if self.user and all(33 <= ord(c) <= 126 for c in self.user):
            hdrs['X-MaxLean-User'] = self.user
        if sid:
            hdrs['Mcp-Session-Id'] = sid
        return hdrs

    def _opener(self):
        if not self.remote:
            return urllib.request.build_opener(urllib.request.ProxyHandler({}))
        if sys.platform == 'darwin' and not (os.environ.get('SSL_CERT_FILE') or os.environ.get('SSL_CERT_DIR')):
            return urllib.request.build_opener(urllib.request.HTTPSHandler(context=_mac_tls_context()))
        return urllib.request.build_opener()

    def _acquire_rate_slot(self, max_wait=None, deadline=None):
        """滑动 60 秒窗口限速；若需要等待超过 max_wait 或超过 deadline 则立即抛 MaxLeanRateLimitError。"""
        while True:
            now = time.time()
            with self._lock:
                if self._dead:
                    raise MaxLeanAuthError(self._auth_error or 'MaxLean MCP 已熔断')
                if self._cooldown_until > now:
                    wait_s = self._cooldown_until - now
                    if max_wait is not None and wait_s > max_wait:
                        raise MaxLeanRateLimitError(f'MaxLean MCP 冷却中（剩余 {wait_s:.1f}s）')
                else:
                    cutoff = now - 60.0
                    while self._req_times and self._req_times[0] <= cutoff:
                        self._req_times.popleft()
                    if len(self._req_times) < self.rpm:
                        self._req_times.append(now)
                        return
                    wait_s = max(0.05, self._req_times[0] + 60.0 - now)
            if deadline is not None and now + wait_s >= deadline:
                raise MaxLeanRateLimitError('超过本轮时长上限，跳过 MaxLean 等待')
            if max_wait is not None and wait_s > max_wait:
                raise MaxLeanRateLimitError(f'MaxLean 本地 RPM 配额已满（需等 {wait_s:.1f}s）')
            time.sleep(min(wait_s, 1.0))

    def _raw_post(self, payload, sid=None, timeout=None, deadline=None):
        raw = json.dumps(payload, ensure_ascii=False).encode('utf-8')
        if self.remote and len(raw) > MAX_PAYLOAD_BYTES:
            raise ValueError(f'MaxLean 请求体超过公网限制（{len(raw)} > {MAX_PAYLOAD_BYTES} 字节）')
        req_timeout = float(timeout or self.timeout)
        if deadline is not None:
            left = deadline - time.time()
            if left <= 0:
                raise TimeoutError('已到本轮时长上限')
            req_timeout = min(req_timeout, max(5.0, left))
        url = self._request_url()
        hdrs = self._headers(sid)
        if self._transport is not None:
            status, resp_hdrs, text = self._transport(url, raw, hdrs, req_timeout)
            low = {str(k).lower(): v for k, v in (resp_hdrs or {}).items()}
            return status, low.get('mcp-session-id'), parse_mcp_body(text)
        req = urllib.request.Request(url, data=raw, headers=hdrs, method='POST')
        with self._opener().open(req, timeout=req_timeout) as resp:
            out_sid = resp.headers.get('Mcp-Session-Id') or resp.headers.get('mcp-session-id')
            text = resp.read().decode('utf-8', errors='replace')
            return resp.status, out_sid, parse_mcp_body(text)

    def _next_id(self):
        with self._lock:
            self._req_id += 1
            return self._req_id

    def _ensure_sid(self, timeout=30.0, deadline=None, force=False):
        if not force:
            with self._lock:
                if self._sid:
                    return self._sid
        with self._init_lock:
            if not force:
                with self._lock:
                    if self._sid:
                        return self._sid
            payload = {
                'jsonrpc': '2.0',
                'id': self._next_id(),
                'method': 'initialize',
                'params': {
                    'protocolVersion': PROTOCOL_VERSION,
                    'capabilities': {},
                    'clientInfo': CLIENT_INFO,
                },
            }
            _, sid, _ = self._raw_post(payload, sid=None, timeout=min(timeout, 30.0), deadline=deadline)
            with self._lock:
                self._sid = sid or ''
                return self._sid

    def _handle_http_error(self, e):
        try:
            body = e.read().decode('utf-8', errors='replace')
        except Exception:  # noqa: BLE001
            body = ''
        finally:
            try:
                e.close()
            except Exception:  # noqa: BLE001
                pass
        snippet = ' '.join(body.split())[:250]
        retry_after = None
        try:
            ra = e.headers.get('Retry-After') if getattr(e, 'headers', None) else None
            if ra and str(ra).strip().isdigit():
                retry_after = int(str(ra).strip())
        except Exception:  # noqa: BLE001
            pass
        if e.code in (401, 403):
            msg = f'HTTP {e.code}: {snippet}' if snippet else f'HTTP {e.code}'
            with self._lock:
                self._dead = True
                self._auth_error = msg
            self._bump('mcp_failed')
            raise MaxLeanAuthError(msg) from None
        if e.code == 429:
            cool = min(60, max(5, retry_after or 30))
            with self._lock:
                self._cooldown_until = max(self._cooldown_until, time.time() + cool)
            self._bump('mcp_failed')
            wait = retry_after or cool
            raise MaxLeanRateLimitError(f'HTTP 429，请等 {wait} 秒再试。{snippet}', wait) from None
        if e.code == 503:
            cool = min(15, max(2, retry_after or 2))
            with self._lock:
                self._cooldown_until = max(self._cooldown_until, time.time() + cool)
            self._bump('mcp_failed')
            wait = retry_after or cool
            raise MaxLeanRateLimitError(f'HTTP 503，请等 {wait} 秒再试。{snippet}', wait) from None
        self._bump('mcp_failed')
        raise MaxLeanError(f'HTTP {e.code}: {snippet}') from None

    def rpc(self, method, params, timeout=None, deadline=None, max_wait=2.0):
        """发一条 JSON-RPC 请求：自动初始化/重建 404 会话、限并发与 RPM、503 短退避重试一次。"""
        self._acquire_rate_slot(max_wait=max_wait, deadline=deadline)
        sem_wait = max_wait if max_wait is not None else self.timeout
        if deadline is not None:
            left = deadline - time.time()
            if left <= 0:
                raise TimeoutError('已到本轮时长上限')
            sem_wait = min(sem_wait, left)
        if not self._sem.acquire(timeout=max(0.05, sem_wait)):
            raise MaxLeanRateLimitError('MaxLean 并发槽已满')
        try:
            for attempt in range(2):
                try:
                    sid = self._ensure_sid(timeout=timeout or self.timeout, deadline=deadline, force=(attempt > 0 and self._sid is None))
                    payload = {'jsonrpc': '2.0', 'id': self._next_id(), 'method': method, 'params': params}
                    _, out_sid, body = self._raw_post(payload, sid=sid or None, timeout=timeout, deadline=deadline)
                    with self._lock:
                        if out_sid:
                            self._sid = out_sid
                        self._consec_errors = 0
                    return body
                except urllib.error.HTTPError as e:
                    if e.code == 404 and attempt == 0 and max_wait != 0:
                        try:
                            e.close()
                        except Exception:  # noqa: BLE001
                            pass
                        with self._lock:
                            self._sid = None
                        continue
                    if e.code == 503 and attempt == 0:
                        ra = 2.0
                        try:
                            hdr_ra = e.headers.get('Retry-After') if getattr(e, 'headers', None) else None
                            if hdr_ra and str(hdr_ra).strip().isdigit():
                                ra = min(4.0, max(0.5, float(hdr_ra)))
                        except Exception:  # noqa: BLE001
                            pass
                        if (max_wait is None or ra <= max_wait) and (deadline is None or time.time() + ra < deadline):
                            try:
                                e.close()
                            except Exception:  # noqa: BLE001
                                pass
                            time.sleep(ra)
                            continue
                    self._handle_http_error(e)
                except MaxLeanError:
                    raise
                except Exception as e:  # noqa: BLE001
                    with self._lock:
                        self._consec_errors += 1
                        if self._consec_errors >= 5:
                            self._cooldown_until = max(self._cooldown_until, time.time() + 60.0)
                    self._bump('mcp_failed')
                    if isinstance(getattr(e, 'reason', e), ssl.SSLCertVerificationError):
                        raise MaxLeanError('无法验证 MaxLean 的 HTTPS 证书，请检查系统时间、更新系统根证书或设置 SSL_CERT_FILE') from None
                    raise MaxLeanError(str(e)[:250]) from None
            raise MaxLeanError('MaxLean RPC 重试耗尽')
        finally:
            self._sem.release()

    def health(self, timeout=10.0):
        base = self.url[:-4] if self.url.endswith('/mcp') else self.url
        req = urllib.request.Request(f'{base}/healthz', headers={'User-Agent': 'paper-audit-desk-ai'})
        with self._opener().open(req, timeout=timeout) as r:
            text = r.read().decode('utf-8', errors='replace')
            try:
                return json.loads(text)
            except ValueError:
                return {'status': text.strip()}

    def call_tool(self, name, arguments=None, timeout=None, deadline=None, max_wait=2.0):
        clean = sanitize_tool_args(name, arguments or {}, remote=self.remote)
        stat_key = {
            'lean_search': 'mcp_search',
            'lean_check': 'mcp_check',
            'lean_try': 'mcp_try',
            'lean_verify': 'mcp_verify',
            'lean_workspace': 'mcp_workspace',
            'lean_swarm': 'mcp_swarm',
        }.get(name, 'mcp_call')
        body = self.rpc('tools/call', {'name': name, 'arguments': clean}, timeout=timeout, deadline=deadline, max_wait=max_wait)
        self._bump(stat_key)
        return unwrap_tool_result(body)

    def read_resource(self, uri, timeout=None, deadline=None, max_wait=2.0):
        body = self.rpc('resources/read', {'uri': uri}, timeout=timeout, deadline=deadline, max_wait=max_wait)
        self._bump('mcp_resource')
        if 'error' in body:
            raise MaxLeanError(str(body['error']))
        contents = (body.get('result') or {}).get('contents') or []
        if contents and isinstance(contents[0], dict) and 'text' in contents[0]:
            return contents[0]['text']
        return body.get('result') or {}

    def search(self, query=None, queries=None, mode='auto', compact=True, namespace=None, limit=4,
               goal_id=None, session_id=None, file=None, deadline=None, max_wait=2.0):
        args = {'mode': mode, 'compact': bool(compact), 'limit': _clamp_int(limit, 1, 50)}
        if queries is not None:
            args['queries'] = list(queries)[:MAX_SEARCH_BATCH]
        elif query is not None:
            args['query'] = str(query)
        if namespace:
            args['namespace'] = str(namespace)
        if goal_id:
            args['goal_id'] = str(goal_id)
        if session_id:
            args['session_id'] = str(session_id)
        if file:
            args['file'] = str(file)
        return self.call_tool('lean_search', args, timeout=20.0, deadline=deadline, max_wait=max_wait)

    def check(self, code=None, session_id=None, file=None, edits=None, edits_batch=None,
              autopilot=False, auto_repair=False, auto_solve=False, goal_line=None, focus_decl=None,
              strict_ci=False, audit_ci_lint=False, wrap_namespace=None, include_goals=True,
              max_errors=10, max_goals=8, max_heartbeats=None, timeout_ms=45_000,
              dry_run=None, commit_first_ok=None, deadline=None, max_wait=2.0):
        args = {
            'include_goals': bool(include_goals),
            'max_errors': int(max_errors),
            'max_goals': int(max_goals),
            'timeout_ms': int(timeout_ms),
            'strict_ci': bool(strict_ci),
            'audit_ci_lint': bool(audit_ci_lint),
        }
        if code is not None:
            args['code'] = code
        if session_id is not None:
            args['session_id'] = session_id
        if file is not None:
            args['file'] = file
        if edits is not None:
            args['edits'] = edits
        if edits_batch is not None:
            args['edits_batch'] = edits_batch
        if autopilot:
            args['autopilot'] = True
        if auto_repair:
            args['auto_repair'] = True
        if auto_solve:
            args['auto_solve'] = True
        if goal_line is not None:
            args['goal_line'] = int(goal_line)
        if focus_decl:
            args['focus_decl'] = str(focus_decl)
        if wrap_namespace:
            args['wrap_namespace'] = str(wrap_namespace)
        if max_heartbeats is not None:
            args['max_heartbeats'] = int(max_heartbeats)
        if dry_run is not None:
            args['dry_run'] = bool(dry_run)
        if commit_first_ok is not None:
            args['commit_first_ok'] = bool(commit_first_ok)
        return self.call_tool('lean_check', args, timeout=min(self.timeout, timeout_ms / 1000.0 + 15.0),
                              deadline=deadline, max_wait=max_wait)

    def try_tactic(self, mode='solve', code=None, session_id=None, file=None, line=None,
                   goal_id=None, goal_ids=None, candidates=None, auto_commit=False,
                   replace_line=False, budget_ms=25_000, deadline=None, max_wait=2.0):
        args = {'mode': str(mode), 'budget_ms': int(budget_ms)}
        if code is not None:
            args['code'] = code
        if session_id is not None:
            args['session_id'] = session_id
        if file is not None:
            args['file'] = file
        if line is not None:
            args['line'] = int(line)
        if goal_id is not None:
            args['goal_id'] = str(goal_id)
        if goal_ids is not None:
            args['goal_ids'] = list(goal_ids)[:12]
        if candidates is not None:
            args['candidates'] = list(candidates)[:32]
        if auto_commit:
            args['auto_commit'] = True
        if replace_line:
            args['replace_line'] = True
        return self.call_tool('lean_try', args, timeout=min(self.timeout, budget_ms / 1000.0 + 20.0),
                              deadline=deadline, max_wait=max_wait)

    def verify(self, code=None, session_id=None, file=None, mode='certify', kernel='fast',
               strict_ci=False, audit_ci_lint=False, minify=False, mathlib_only=False,
               apply_minimal_imports=False, include_minified_code=False, allow_native_decide=False,
               spec_lock=None, max_heartbeats=None, timeout_ms=55_000, deadline=None, max_wait=2.0):
        args = {
            'mode': str(mode),
            'kernel': str(kernel),
            'strict_ci': bool(strict_ci),
            'audit_ci_lint': bool(audit_ci_lint),
            'minify': bool(minify),
            'mathlib_only': bool(mathlib_only),
            'apply_minimal_imports': bool(apply_minimal_imports),
            'include_minified_code': bool(include_minified_code),
            'allow_native_decide': bool(allow_native_decide),
            'timeout_ms': int(timeout_ms),
        }
        if code is not None:
            args['code'] = code
        if session_id is not None:
            args['session_id'] = session_id
        if file is not None:
            args['file'] = file
        if spec_lock is not None:
            args['spec_lock'] = spec_lock
        if max_heartbeats is not None:
            args['max_heartbeats'] = int(max_heartbeats)
        return self.call_tool('lean_verify', args, timeout=min(self.timeout, timeout_ms / 1000.0 + 15.0),
                              deadline=deadline, max_wait=max_wait)

    def workspace_open(self, files, deadline=None, max_wait=2.0):
        res = self.call_tool('lean_workspace', {'action': 'open', 'files': dict(files)},
                             timeout=25.0, deadline=deadline, max_wait=max_wait)
        sid = extract_session_id(res)
        if not sid:
            raise MaxLeanError(f'lean_workspace(open) 未返回 session_id：{str(res)[:200]}')
        return sid

    def workspace_read(self, session_id, file='Main.lean', start_line=None, end_line=None, deadline=None, max_wait=2.0):
        args = {'action': 'read', 'session_id': session_id, 'file': file}
        if start_line is not None:
            args['start_line'] = int(start_line)
        if end_line is not None:
            args['end_line'] = int(end_line)
        res = self.call_tool('lean_workspace', args, timeout=20.0, deadline=deadline, max_wait=max_wait)
        return extract_read_text(res)

    def workspace_patch(self, session_id, edits, file='Main.lean', deadline=None, max_wait=2.0):
        return self.call_tool('lean_workspace', {'action': 'patch', 'session_id': session_id, 'file': file, 'edits': edits},
                              timeout=20.0, deadline=deadline, max_wait=max_wait)

    def workspace_close(self, session_id):
        if not session_id:
            return
        try:
            self.call_tool('lean_workspace', {'action': 'close', 'session_id': session_id}, timeout=10.0, max_wait=1.0)
        except Exception:  # noqa: BLE001
            pass

    @contextlib.contextmanager
    def session(self, files, default_file=None, deadline=None, max_wait=2.0):
        """打开单个持久化 lean_workspace 会话，复用服务端 MEM_SNAP_V1 快照，退出时统一 close 一次。"""
        fname = default_file or next(iter(files.keys()))
        sid = self.workspace_open(files, deadline=deadline, max_wait=max_wait)
        sess = MaxLeanSession(self, sid, fname, files.get(fname, ''))
        try:
            yield sess
        finally:
            self.workspace_close(sid)


class MaxLeanSession:
    """单个持久化远端工作区会话封装，跟踪当前文件文本，避免重复上传整文件。"""

    def __init__(self, client, session_id, file='Main.lean', text=''):
        self.client = client
        self.session_id = session_id
        self.file = file
        self.text = text

    def check(self, edits=None, autopilot=False, auto_repair=False, auto_solve=False,
              goal_line=None, focus_decl=None, strict_ci=False, audit_ci_lint=False,
              include_goals=True, max_heartbeats=None, timeout_ms=45_000, deadline=None, max_wait=2.0):
        return self.client.check(
            session_id=self.session_id, file=self.file, edits=edits,
            autopilot=autopilot, auto_repair=auto_repair, auto_solve=auto_solve,
            goal_line=goal_line, focus_decl=focus_decl, strict_ci=strict_ci,
            audit_ci_lint=audit_ci_lint, include_goals=include_goals,
            max_heartbeats=max_heartbeats, timeout_ms=timeout_ms,
            deadline=deadline, max_wait=max_wait,
        )

    def try_tactic(self, mode='solve', line=None, goal_id=None, goal_ids=None, candidates=None,
                   auto_commit=True, replace_line=False, budget_ms=25_000, deadline=None, max_wait=2.0):
        return self.client.try_tactic(
            mode=mode, session_id=self.session_id, file=self.file, line=line,
            goal_id=goal_id, goal_ids=goal_ids, candidates=candidates,
            auto_commit=auto_commit, replace_line=replace_line,
            budget_ms=budget_ms, deadline=deadline, max_wait=max_wait,
        )

    def verify(self, **kwargs):
        return self.client.verify(session_id=self.session_id, file=self.file, **kwargs)

    def read(self, start_line=None, end_line=None, deadline=None, max_wait=2.0):
        txt = self.client.workspace_read(self.session_id, file=self.file, start_line=start_line,
                                         end_line=end_line, deadline=deadline, max_wait=max_wait)
        if start_line is None and end_line is None and txt:
            self.text = txt
        return txt

    def replace_all_text(self, new_text, autopilot=False, audit_ci_lint=False, include_goals=True,
                         max_heartbeats=None, timeout_ms=45_000, deadline=None, max_wait=2.0):
        """用 1-based 行号增量替换整个文件正文，保留已打开的 session_id。"""
        n_lines = max(1, len((self.text or '').split('\n')))
        res = self.check(
            edits=[{'start_line': 1, 'end_line': n_lines, 'replacement': new_text}],
            autopilot=autopilot, audit_ci_lint=audit_ci_lint, include_goals=include_goals,
            max_heartbeats=max_heartbeats, timeout_ms=timeout_ms, deadline=deadline, max_wait=max_wait,
        )
        self.text = new_text
        if res.get('autopilot_applied') or res.get('autopilot_committed') or res.get('autopilot_healed'):
            try:
                self.read(deadline=deadline, max_wait=max_wait)
            except Exception:  # noqa: BLE001
                pass
        return res

    def replace_namespace_block(self, sub_mod, new_body, autopilot=False, include_goals=True,
                                max_heartbeats=None, timeout_ms=45_000, deadline=None, max_wait=2.0):
        """只替换末尾 `namespace <sub_mod> ... end <sub_mod>` 块，完整保留前缀 MEM_SNAP_V1 缓存。"""
        lines = (self.text or '').replace('\r\n', '\n').split('\n')
        start_idx = next((i for i, l in enumerate(lines) if l.strip() == f'namespace {sub_mod}'), None)
        end_idx = next((i for i in range(len(lines) - 1, -1, -1) if lines[i].strip() == f'end {sub_mod}'), None)
        if start_idx is None or end_idx is None or end_idx <= start_idx:
            # 兜底重读一次，防止 autopilot 改过行号
            self.read(deadline=deadline, max_wait=max_wait)
            lines = (self.text or '').replace('\r\n', '\n').split('\n')
            start_idx = next((i for i, l in enumerate(lines) if l.strip() == f'namespace {sub_mod}'), None)
            end_idx = next((i for i in range(len(lines) - 1, -1, -1) if lines[i].strip() == f'end {sub_mod}'), None)
            if start_idx is None or end_idx is None or end_idx <= start_idx:
                raise MaxLeanError(f'工作区文件里找不到 namespace {sub_mod} 块')
        block = f'namespace {sub_mod}\n\n{new_body.strip()}\n\nend {sub_mod}'
        res = self.check(
            edits=[{'start_line': start_idx + 1, 'end_line': end_idx + 1, 'replacement': block}],
            autopilot=autopilot, include_goals=include_goals,
            max_heartbeats=max_heartbeats, timeout_ms=timeout_ms, deadline=deadline, max_wait=max_wait,
        )
        new_lines = lines[:start_idx] + block.split('\n') + lines[end_idx + 1:]
        self.text = '\n'.join(new_lines)
        if res.get('autopilot_applied') or res.get('autopilot_committed') or res.get('autopilot_healed'):
            try:
                self.read(deadline=deadline, max_wait=max_wait)
            except Exception:  # noqa: BLE001
                pass
        return res

    def search(self, **kwargs):
        return self.client.search(session_id=self.session_id, file=self.file, **kwargs)


# 投稿用独立的共享租户，由网关在所有机器间统一调度。每份投稿最多三次 POST
# （initialize、lean_verify、仅等价证明再 lean_check），每分钟最多 36 × 3 < 120。
SUBMISSION_USER = 'pad-submit'
SUBMISSION_CONCURRENCY = 2
SUBMISSION_RPM = 36
SUBMISSION_HEARTBEATS = 100_000
SUBMISSION_TIMEOUT_MS = 4_000
SUBMISSION_HTTP_SECONDS = 8


@contextlib.contextmanager
def _submission_slot():
    """同一系统用户的所有 desk.py 进程共享并发、滑动窗口和冷却时间。只记录时间戳。"""
    cache = Path(os.environ.get('XDG_CACHE_HOME') or Path.home() / '.cache') / 'paper-audit-desk'
    cache.mkdir(mode=0o700, parents=True, exist_ok=True)
    with contextlib.closing(sqlite3.connect(cache / 'maxlean.sqlite3', timeout=1)) as db:
        # 获取名额和记账在同一写事务内完成。网络请求期间不持锁，进程崩溃后名额自动过期。
        with db:
            db.execute('BEGIN IMMEDIATE')
            db.execute('CREATE TABLE IF NOT EXISTS checks (started REAL, active_until REAL, retry_at REAL)')
            now = time.time()
            db.execute('DELETE FROM checks WHERE started <= ? AND retry_at <= ?', (now - 60, now))
            active, recent, retry_at = db.execute(
                'SELECT sum(active_until > ?), sum(started > ?), max(retry_at) FROM checks', (now, now - 60)
            ).fetchone()
            if retry_at and retry_at > now:
                raise MaxLeanRateLimitError(f'MaxLean 冷却中，请等 {int(retry_at - now) + 1} 秒再试')
            if (active or 0) >= SUBMISSION_CONCURRENCY:
                raise MaxLeanRateLimitError(f'本机已有 {SUBMISSION_CONCURRENCY} 份投稿在检查，请等一份完成后再试')
            if (recent or 0) >= SUBMISSION_RPM:
                raise MaxLeanRateLimitError('本机一分钟内检查次数已达上限，请稍后再试')
            expires = now + 3 * SUBMISSION_HTTP_SECONDS + 2
            ticket = db.execute('INSERT INTO checks VALUES (?, ?, 0)', (now, expires)).lastrowid
        cooldown = 0
        try:
            yield
        except MaxLeanRateLimitError as e:
            cooldown = max(2, e.retry_after)
            raise
        except MaxLeanError:
            cooldown = 5
            raise
        finally:
            with db:
                db.execute('UPDATE checks SET active_until = 0, retry_at = ? WHERE rowid = ? AND started = ?',
                           (time.time() + cooldown, ticket, now))


def _submission_response(result):
    status = str(result.get('status') or '').upper()
    reason = str(result.get('reason') or result.get('message') or '').lower()
    if (result.get('timed_out') or status in ('TIMEOUT', 'TIMED_OUT', 'BUSY', 'OVERLOADED', 'RATE_LIMITED')
            or 'timed out' in reason or 'deterministic timeout' in reason):
        raise MaxLeanError('MaxLean 繁忙或超时，请稍后再试。若用完心跳预算，请精简证明或加 --local')
    if result.get('is_error') or not status:
        raise MaxLeanError(str(result.get('message') or result.get('text') or '没有收到 MaxLean 检查结果')[:240])
    return result


def verify_submission(code, equiv_audit=''):
    """认证用户代码。仅在认证成功后，才让 lean_check 运行审计台自带的等价检查器。"""
    if len((code + equiv_audit).encode('utf-8')) > 256 * 1024:
        raise MaxLeanError('裁剪后仍超过云端预检的 256 KiB 上限，请拆分证明或加 --local')
    client = MaxLeanClient(user=SUBMISSION_USER, concurrency=SUBMISSION_CONCURRENCY,
                           rpm=SUBMISSION_RPM, timeout=SUBMISSION_HTTP_SECONDS)
    limits = dict(max_heartbeats=SUBMISSION_HEARTBEATS, timeout_ms=SUBMISSION_TIMEOUT_MS, max_wait=0)
    with _submission_slot():
        result = _submission_response(client.verify(code=code, mode='certify', allow_native_decide=False, **limits))
        audit = None
        if (equiv_audit and str(result.get('status')).upper() == 'VERIFIED' and not result.get('error_count')
                and not result.get('sorry_count') and not result.get('custom_axioms')):
            audit = _submission_response(client.check(code=code + equiv_audit, include_goals=False, **limits))
        return result, audit


# ---- 全局单例客户端（按环境变量懒初始化，供 ai_desk / lean_check 共享） ----
_CLIENT_LOCK = threading.Lock()
_CLIENT = None
_CLIENT_SIG = None


def _env_sig():
    return (
        os.environ.get('MAXLEAN_MCP_URL', ''),
        os.environ.get('MAXLEAN_API_KEY', ''),
        os.environ.get('MAXLEAN_USER', ''),
        os.environ.get('MAXLEAN_CONCURRENCY', ''),
        os.environ.get('MAXLEAN_RPM', ''),
        os.environ.get('MAXLEAN_TIMEOUT', ''),
    )


def default_client():
    global _CLIENT, _CLIENT_SIG
    sig = _env_sig()
    with _CLIENT_LOCK:
        if _CLIENT is None or _CLIENT_SIG != sig:
            _CLIENT = MaxLeanClient()
            _CLIENT_SIG = sig
        return _CLIENT


def available():
    return configured() and default_client().is_available()


def configure_shard(lane='all', shard=0, shards=1):
    """按分片自动分摊全令牌的 10 并发 / 120 RPM 上限，并给各分片隔离 X-MaxLean-User。"""
    if not configured():
        return
    c = default_client()
    total = max(1, int(shards or 1))
    has_conc = os.environ.get('MAXLEAN_CONCURRENCY', '').strip().isdigit()
    has_rpm = os.environ.get('MAXLEAN_RPM', '').strip().isdigit()
    conc = None
    rpm = None
    if not has_conc:
        conc = max(1, min(2, 4 // total)) if lane == 'fast' else max(1, min(3, 8 // total))
    if not has_rpm:
        rpm = max(6, 30 // total) if lane == 'fast' else max(8, 90 // total)
    base_user = os.environ.get('MAXLEAN_USER') or DEFAULT_USER
    suffix = f'-{lane[0]}{shard}' if total > 1 else ''
    c.configure_limits(concurrency=conc, rpm=rpm, user=_sanitize_user(base_user, suffix))


def reset():
    if configured():
        default_client().reset()
    with _CLIENT_LOCK:
        if _CLIENT is not None:
            _CLIENT.reset()


def stats():
    if configured():
        return default_client().stats()
    with _CLIENT_LOCK:
        if _CLIENT is None:
            return {}
        return _CLIENT.stats()


def auth_error():
    if configured():
        return default_client().auth_error()
    with _CLIENT_LOCK:
        if _CLIENT is None:
            return ''
        return _CLIENT.auth_error()


def lookup_error_hints(errors, goals=None, client=None, session_id=None, file=None, deadline=None):
    """根据编译报错与当前目标，最多用 1–2 次 sub-5ms lean_search 生成 Mathlib 4.36.0 签名提示。"""
    c = client or (default_client() if available() else None)
    if c is None or not c.is_available():
        return []
    idents, insts = extract_error_identifiers(errors)
    hints = []
    if idents:
        try:
            r = c.search(mode='api_card', queries=idents, compact=True, limit=3,
                         session_id=session_id, file=file, deadline=deadline)
            hints.extend(format_search_hints(r, limit=8))
        except Exception:  # noqa: BLE001
            pass
    for inst in insts[:1]:
        try:
            r = c.search(mode='missing_instance', query=inst, compact=True, limit=3,
                         session_id=session_id, file=file, deadline=deadline)
            hints.extend(format_search_hints(r, limit=3))
        except Exception:  # noqa: BLE001
            pass
    if not hints and goals:
        gid = next((g.get('goal_id') for g in goals if isinstance(g, dict) and g.get('goal_id')), None)
        if gid:
            try:
                r = c.search(goal_id=gid, compact=True, limit=4, session_id=session_id, file=file, deadline=deadline)
                hints.extend(format_search_hints(r, limit=4))
            except Exception:  # noqa: BLE001
                pass
    return hints


def main():
    a = sys.argv[1:]
    if not a or a[0] in ('-h', '--help'):
        print(__doc__.strip())
        return
    c = default_client()
    cmd = a[0]
    if cmd == 'health':
        print(json.dumps(c.health(), ensure_ascii=False, indent=2))
    elif cmd == 'smoke':
        res = c.check(code='import Mathlib.Data.Real.Basic\ntheorem smoke_ok (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x\n')
        print(json.dumps(res, ensure_ascii=False, indent=2))
    elif cmd == 'search':
        if len(a) < 2:
            sys.exit('Usage: maxlean_mcp.py search <query> [query2 ...]')
        qs = a[1:]
        res = c.search(mode='api_card', queries=qs, compact=True, limit=4) if len(qs) > 1 else c.search(query=qs[0], compact=True, limit=6)
        print(json.dumps(res, ensure_ascii=False, indent=2))
    elif cmd == 'call':
        if len(a) < 2:
            sys.exit("Usage: maxlean_mcp.py call <tool_name> '<json_args>'")
        args = json.loads(a[2]) if len(a) >= 3 else {}
        res = c.call_tool(a[1], args)
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        sys.exit(f'Unknown command: {cmd}')


if __name__ == '__main__':
    main()
