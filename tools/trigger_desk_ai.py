#!/usr/bin/env python3
"""智能唤醒 / 自续跑审计台 AI 工作流（desk-ai.yml 与 desk-ai-slow.yml）。

解决两个长期导致审计台 AI 停摆的问题：
1. GitHub Actions 的 schedule 定时触发经常被推迟或丢掉 10–18 小时；
2. 无条件触发 workflow_dispatch 或绑定 workflow_run: [lean] 会在高并发时不断取消 pending 队列造成活锁饥饿。

策略（幂等、防活锁）：
- 先按本地 data/ 跑 ai_desk.plan(lane)：没有待办（shards == 0）直接跳过，不占 runner；
- 检查该 workflow 最近 10 条运行。若仍有其他未完成的运行，只有在它们全是主分支机器人
  首次触发、排队至少 20 分钟、没有任何作业且两次核对结果一致时，才允许唤醒一次。
  有多条时，还要确认最近两次排队之间有同类请求成功运行。
- 否则调用 GitHub REST API 触发一次 workflow_dispatch（ref=main）。

任何网络或权限错误只打告警、返回 0，绝不拖垮上游的 record / expire job。

用法：python3 tools/trigger_desk_ai.py [fast|slow|both]
"""
import json
import os
import sys
import urllib.error
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ai_desk  # noqa: E402

WORKFLOWS = {
    'fast': 'desk-ai.yml',
    'slow': 'desk-ai-slow.yml',
}
PENDING_STATUSES = {'queued', 'pending', 'waiting', 'requested'}
EMPTY_QUEUE_GRACE = timedelta(minutes=20)


def _bot_request(r, wf):
    return (r.get('event') == 'workflow_dispatch' and r.get('head_branch') == 'main'
            and r.get('path') == f'.github/workflows/{wf}'
            and type(r.get('run_attempt')) is int and r['run_attempt'] == 1
            and all(isinstance(r.get(k), dict) and r[k].get('login') == 'github-actions[bot]'
                    for k in ('actor', 'triggering_actor')))


def _empty_dispatches(call, repo, wf, ref, cur_id, runs, path):
    """所有未完成项都须是超时的空请求。任一项无法核实就保留队列。"""
    if ref != 'main':
        return ()
    cutoff = datetime.now(timezone.utc) - EMPTY_QUEUE_GRACE

    def snapshot(rows):
        pending = {}
        for r in rows:
            rid = r.get('id')
            if str(rid) == cur_id or r.get('status') == 'completed':
                continue
            if (type(rid) is not int or rid < 1 or rid in pending or r.get('status') != 'queued'
                    or not _bot_request(r, wf) or not isinstance(r.get('head_sha'), str)
                    or not r['head_sha'] or r.get('created_at') != r.get('updated_at')):
                return {}
            try:
                created = datetime.strptime(r['created_at'], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc)
            except (KeyError, TypeError, ValueError):
                return {}
            if created > cutoff:
                return {}
            pending[rid] = (created, r['head_sha'], r.get('run_number'))
        if len(pending) > 1:
            # 排队的请求可能很晚才启动。最近两次空排队之间须有成功的同类运行，
            # 否则上次补发也可能仍在等，继续补发只会累积更多请求。
            numbers = [v[2] for v in pending.values()]
            if any(type(n) is not int or n < 1 for n in numbers) or len(set(numbers)) != len(numbers):
                return {}
            low, high = sorted(numbers)[-2:]
            if not any(type(r.get('run_number')) is int and low < r['run_number'] < high
                       and r.get('status') == 'completed' and r.get('conclusion') == 'success'
                       and _bot_request(r, wf) for r in rows):
                return {}
        return pending

    before = snapshot(runs)
    if not before:
        return ()
    for rid in before:
        jobs = call('GET', f'/repos/{repo}/actions/runs/{rid}/jobs?filter=all&per_page=1')
        if type(jobs.get('total_count')) is not int or jobs['total_count'] != 0 or jobs.get('jobs') != []:
            return ()
    if snapshot(call('GET', path)['workflow_runs']) != before:
        return ()
    return tuple(before)


def github_api(method, path, payload=None, token=None, timeout=15):
    url = 'https://api.github.com' + path
    headers = {
        'Accept': 'application/vnd.github+json',
        'User-Agent': 'paper-audit-desk-trigger',
        'X-GitHub-Api-Version': '2022-11-28',
    }
    if token:
        headers['Authorization'] = 'Bearer ' + token
    data = None
    if payload is not None:
        data = json.dumps(payload).encode('utf-8')
        headers['Content-Type'] = 'application/json'
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode('utf-8').strip()
        return json.loads(raw) if raw else {}


def maybe_dispatch(lane, repo=None, token=None, ref=None, current_run_id=None, api=None, planner=None):
    """按待办量与队列状态决定是否触发某条车道。返回结构化结果字典。"""
    if lane not in WORKFLOWS:
        raise ValueError(f'未知车道：{lane}（应为 fast 或 slow）')
    repo = repo or os.environ.get('GITHUB_REPOSITORY', 'lizaixi01/paper-audit-desk')
    token = token if token is not None else (os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN') or '')
    ref = ref or os.environ.get('DESK_AI_REF', 'main')
    cur_id = str(current_run_id if current_run_id is not None else (os.environ.get('GITHUB_RUN_ID') or '')).strip()
    wf = WORKFLOWS[lane]
    plan_fn = planner or ai_desk.plan
    p = plan_fn(lane)
    if not p.get('shards'):
        return {'lane': lane, 'workflow': wf, 'action': 'skip', 'reason': 'idle',
                'total': p.get('total', 0), 'shards': 0}
    if not token and api is None:
        return {'lane': lane, 'workflow': wf, 'action': 'skip', 'reason': 'no_token',
                'total': p.get('total', 0), 'shards': p.get('shards', 0)}
    call = api or (lambda method, path, payload=None: github_api(method, path, payload=payload, token=token))
    try:
        path = f'/repos/{repo}/actions/workflows/{wf}/runs?per_page=10'
        runs = call('GET', path)['workflow_runs']
        empty_ids = ()
        for r in runs:
            rid = str(r.get('id') or '')
            if cur_id and rid == cur_id:
                continue
            if r.get('status') in PENDING_STATUSES:
                empty_ids = _empty_dispatches(call, repo, wf, ref, cur_id, runs, path)
                if empty_ids:
                    break
                return {'lane': lane, 'workflow': wf, 'action': 'skip', 'reason': 'already_pending',
                        'pending_id': r.get('id'), 'pending_status': r.get('status'),
                        'total': p.get('total', 0), 'shards': p.get('shards', 0)}
        call('POST', f'/repos/{repo}/actions/workflows/{wf}/dispatches', {'ref': ref})
        return {'lane': lane, 'workflow': wf, 'action': 'dispatched',
                **({'reason': 'empty_queue_timeout', 'empty_run_id': empty_ids[0],
                   'empty_run_ids': list(empty_ids)} if empty_ids else {}),
                'total': p.get('total', 0), 'shards': p.get('shards', 0)}
    except urllib.error.HTTPError as e:
        body = ''
        try:
            body = e.read().decode('utf-8', 'replace')[:200]
        except Exception:
            pass
        return {'lane': lane, 'workflow': wf, 'action': 'error', 'reason': f'http_{e.code}',
                'detail': body, 'total': p.get('total', 0), 'shards': p.get('shards', 0)}
    except Exception as e:
        return {'lane': lane, 'workflow': wf, 'action': 'error', 'reason': type(e).__name__,
                'detail': str(e)[:200], 'total': p.get('total', 0), 'shards': p.get('shards', 0)}


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    target = args[0] if args else 'both'
    if target == 'both':
        lanes = ['fast', 'slow']
    elif target in WORKFLOWS:
        lanes = [target]
    else:
        print(f'用法：python3 tools/trigger_desk_ai.py [fast|slow|both]（收到 {target!r}）', file=sys.stderr)
        return 1
    out = [maybe_dispatch(lane) for lane in lanes]
    for row in out:
        print('trigger_desk_ai:', json.dumps(row, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    sys.exit(main())
