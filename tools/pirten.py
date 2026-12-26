"""Pirten via the official Codex CLI. Each request has a fresh, empty home."""
import json
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
import os
from pathlib import Path
import re
import subprocess
import tempfile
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
multi_agent = false
[model_providers.pirten]
name = "Pirten"
base_url = "{URL}"
env_key = "PIRTEN_API_KEY"
wire_api = "responses"
request_max_retries = 0
stream_max_retries = 0
'''

# No repository checkout, personal Codex profile, other provider keys or GitHub tokens.
def complete(prompt, *, model, effort, timeout):
    if not re.fullmatch(r'gpt-[a-zA-Z0-9._-]+', model):
        raise ValueError('Pirten 模型名无效')
    if not os.environ.get('PIRTEN_API_KEY'):
        raise RuntimeError('没有可用的模型渠道：未配置 Pirten')
    with tempfile.TemporaryDirectory(prefix='pad-pirten-') as tmp:
        home = Path(tmp)
        work = home / 'work'
        work.mkdir()
        env = {k: os.environ[k] for k in ('PATH', 'LANG', 'HTTPS_PROXY', 'HTTP_PROXY', 'NO_PROXY',
                                          'PIRTEN_API_KEY') if k in os.environ}
        env.update(HOME=tmp, CODEX_HOME=tmp)
        reply = home / 'reply'
        argv = ['codex', 'exec', '--ephemeral', '--skip-git-repo-check', '--sandbox', 'read-only',
                '--model', model, '--json', '--output-last-message', str(reply)]
        if effort in ('low', 'medium', 'high', 'xhigh'):
            argv.extend(['-c', f'model_reasoning_effort="{effort}"'])
        try:
            with pirten_lean.session(env, timeout) as (extra, tools):
                (home / 'config.toml').write_text(CONFIG + extra, encoding='utf-8')
                r = subprocess.run(argv + ['-'], cwd=work, env=env, input=prompt, text=True,
                                   capture_output=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            raise TimeoutError('Pirten timeout') from None
        except OSError:
            raise RuntimeError('没有可用的模型渠道：Codex CLI 启动失败') from None
        usage = None
        errors = [r.stderr]
        for line in r.stdout.splitlines():
            try:
                event = json.loads(line)
            except ValueError:
                continue
            if event.get('type') == 'turn.completed':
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
        if tools:
            totals['maxlean_tools'] = dict(tools)
        return text, totals
