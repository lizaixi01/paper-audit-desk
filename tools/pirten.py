"""Pirten via the official Codex CLI. Each request has a fresh, empty home."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

URL = 'https://api.pirten.com/v1'
MODEL = 'gpt-6.3-astra'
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
        (home / 'config.toml').write_text(CONFIG, encoding='utf-8')
        env = {k: os.environ[k] for k in ('PATH', 'LANG', 'HTTPS_PROXY', 'HTTP_PROXY', 'NO_PROXY',
                                          'PIRTEN_API_KEY') if k in os.environ}
        env.update(HOME=tmp, CODEX_HOME=tmp)
        reply = home / 'reply'
        argv = ['codex', 'exec', '--ephemeral', '--skip-git-repo-check', '--sandbox', 'read-only',
                '--model', model, '--json', '--output-last-message', str(reply)]
        if effort in ('low', 'medium', 'high', 'xhigh'):
            argv.extend(['-c', f'model_reasoning_effort="{effort}"'])
        try:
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
            reason = 'HTTP ' + status[1] if status else '调用失败'
            raise RuntimeError('没有可用的模型渠道：Pirten ' + reason)
        text = reply.read_text(encoding='utf-8').strip() if reply.exists() else ''
        if not text:
            raise ValueError('Pirten 空回复')
        return text, dict(prompt_tokens=usage.get('input_tokens'), completion_tokens=usage.get('output_tokens'))
