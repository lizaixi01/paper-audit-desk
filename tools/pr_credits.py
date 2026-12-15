"""从本仓库的 GitHub 合并记录给 PR 作者记分。只读公开元数据，不取分支内容。"""
import json
import os

import ci


POINTS = 10
SOURCE = 'github'
KIND = 'merged_pr'


def recent_pulls(repo, since):
    """按更新时间倒序翻页。很早打开的 PR 也可能刚合并。"""
    page = 1
    while True:
        url = (f'https://api.github.com/repos/{repo}/pulls?state=closed&base=main'
               f'&sort=updated&direction=desc&per_page=100&page={page}')
        code, text = ci._get(url)
        if code != 200:
            raise RuntimeError(f'GitHub PR 列表 HTTP {code}')
        pulls = json.loads(text)
        if not isinstance(pulls, list):
            raise ValueError('GitHub PR 列表格式不符')
        for pr in pulls:
            if pr['updated_at'] < since:
                return
            yield pr
        if len(pulls) < 100:
            return
        page += 1


def sync():
    """随 expire 补记。整轮读取成功才写入，失败下次从同一位置重试。"""
    repo = os.environ['GITHUB_REPOSITORY']
    config = ci.load('pr_sync.json', {})
    if not config:
        # 从启用时开始，不追溯旧 PR，也不为引入此规则的 PR 自行加分。
        ci.save('pr_sync.json', dict(repo=repo, since=ci.now()))
        return
    if config['repo'].lower() != repo.lower():
        return  # fork 不向上游的账本追加记录
    credits = ci.load('lean_credits.json', [])
    previous = [r for r in credits if r.get('source') == SOURCE and r.get('kind') == KIND]
    seen = {r['ref'] for r in previous}
    # 以最新已入账时间为准，多查一天容纳跨页移动和接口延迟。用 PR 号去重。
    since = config['since']
    if previous:
        since = max(since, ci.later_than(max(r['merged_at'] for r in previous), -1))
    added = []
    for pr in recent_pulls(repo, since):
        base, author = pr.get('base') or {}, pr.get('user') or {}
        merged = pr.get('merged_at')
        if (not merged or merged < since or base.get('ref') != 'main'
                or (base.get('repo') or {}).get('full_name', '').lower() != repo.lower()
                or author.get('type') != 'User' or not author.get('login')
                or author['login'].lower() in ('desk-ai', 'ghost')):
            continue
        ref = f"#{pr['number']}"
        if ref in seen:
            continue
        seen.add(ref)
        added.append(dict(source=SOURCE, kind=KIND, user=author['login'], ref=ref,
                          points=POINTS, count=1, merged_at=merged))
    if added:
        ci.save('lean_credits.json', credits + sorted(added, key=lambda c: (c['merged_at'], c['ref'])))
