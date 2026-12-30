"""仅核对官方 CLI 本轮的结构化事件和私有临时记录。任何缺失都保持停发。"""
import json
from pathlib import Path
import time


# 与 0.180.0 断流时的事件完全匹配。超时、HTTP 错误、被中止及未知诊断均不续做。
_EOF = 'stream disconnected before completion: stream closed before response.completed'


def _closed_tools(events, thread):
    if (events[0].get('type') != 'thread.started' or events[0].get('thread_id') != thread
            or events[1].get('type') != 'turn.started'
            or events[-2] != dict(type='error', message=_EOF)
            or events[-1] != dict(type='turn.failed', error=dict(message=_EOF))):
        return 0
    pending, done = {}, set()
    for event in events[2:-2]:
        item = event['item']
        uid = item['id']
        name = item.get('tool')
        if (not uid or uid in done or item['type'] != 'mcp_tool_call' or item.get('server') != 'maxlean'
                or name not in ('equiv_check', 'lean_check', 'mathlib_search') or item.get('error')):
            return 0
        if event['type'] == 'item.started' and item.get('status') == 'in_progress' and uid not in pending:
            pending[uid] = name
        elif (event['type'] == 'item.completed' and item.get('status') == 'completed'
              and item.get('result', {}).get('content') and pending.pop(uid, None) == name):
            done.add(uid)
        else:
            return 0
    return 0 if pending else len(done)


def _check_rollout(path, thread, prompt):
    """有些失败也写 task_complete。须匹配本轮输入、错误和所有工具回执。"""
    pending, seen = {}, set()
    turn = used = None
    matched = False
    with path.open(encoding='utf-8') as stream:
        first = json.loads(next(stream))
        if (first['type'] != 'session_meta' or first['payload']['id'] != thread
                or first['payload'].get('model_provider') != 'pirten'):
            return 0
        for line in stream:
            row = json.loads(line)
            data = row['payload']
            kind = data.get('type')
            if row['type'] == 'event_msg':
                if kind == 'task_started':
                    if turn or pending or not data['turn_id']:
                        return 0
                    turn, used, matched = data['turn_id'], None, False
                    seen.clear()
                elif kind == 'token_count' and turn:
                    used = data['info']['last_token_usage']['total_tokens']
                elif kind == 'task_complete':
                    if not turn or data['turn_id'] != turn or pending:
                        return 0
                    if data.get('error'):
                        if (data['error'] != dict(message=_EOF, codex_error_info='other')
                                or data.get('last_agent_message') or not matched or not seen
                                or type(used) is not int or used <= 0
                                or not 0 <= time.time() - data['completed_at'] < 120
                                or next(stream, None) is not None):
                            return 0
                        return used
                    turn = None
                elif kind in ('turn_aborted', 'error'):
                    return 0
            elif row['type'] == 'response_item':
                if kind == 'message' and data.get('role') == 'user':
                    matched = data.get('content') == [dict(type='input_text', text=prompt)]
                elif kind in ('function_call', 'custom_tool_call'):
                    cid = data['call_id']
                    # 0.180.0 有时不写调用状态。下方仍强制匹配输出，同时核对 CLI 的完成事件。
                    if not turn or not cid or cid in seen or data.get('status') not in (None, 'completed'):
                        return 0
                    seen.add(cid)
                    pending[cid] = kind + '_output'
                elif kind in ('function_call_output', 'custom_tool_call_output'):
                    if pending.pop(data['call_id'], None) != kind or not data.get('output'):
                        return 0
                elif kind not in ('message', 'reasoning', 'additional_tools'):
                    return 0
            elif row['type'] in ('session_meta', 'compacted'):
                return 0
    return 0


def resume_point(home, thread, prompt, result):
    """返回可核实的已完成工具数和当前上下文长度。绝不导出原文。"""
    if result.returncode != 1 or result.stderr.strip():
        return None
    try:
        count = _closed_tools([json.loads(line) for line in result.stdout.splitlines()], thread)
        if not count:
            return None
        # macOS 的系统临时目录可位于 /var -> /private/var。只信任宿主创建的根目录。
        root = Path(home).resolve(strict=True)
        path, = (root / 'sessions').glob('**/rollout-*.jsonl')
        if (not path.name.endswith('-' + thread + '.jsonl') or path.resolve() != path.absolute()
                or not path.is_file() or path.stat().st_size > 32 * 1024 * 1024):
            return None
        used = _check_rollout(path, thread, prompt)
        return (count, used) if used else None
    except (OSError, ValueError, KeyError, IndexError, TypeError, AttributeError, StopIteration, RecursionError):
        return None
