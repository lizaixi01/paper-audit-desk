"""按当前规则试算历史贡献榜。默认只读，--csv 导出对照表，--write 由合并后的机器人使用。"""
import argparse
import csv
import json
from collections import defaultdict
from datetime import datetime
from pathlib import Path

import activity
import ci
import lean_desk as ld


def categories(credits):
    users = defaultdict(lambda: defaultdict(int))
    for r in credits:
        if r.get('source', 'desk') == 'desk':
            users[r['user']][r['kind']] += round(100 * r['points'])
    return users


def compare(old, new):
    """用同一批原始记录，和仓库中旧的积分明细逐人对照。只排有分的账号，保留降为零分的人。"""
    def ranks(rows):
        return {r['user']: (i, r['points']) for i, r in enumerate(ci.board([], [], rows), 1) if r['points'] > 0}
    before, after = ranks(old), ranks(new)
    a, b = categories(old), categories(new)
    changes = []
    for user in dict.fromkeys([*after, *before]):
        i, old_score = before.get(user, (None, 0))
        j, score = after.get(user, (None, 0))
        by_kind = {k: (b[user][k] - a[user][k]) / 100 for k in sorted(a[user].keys() | b[user].keys())}
        changes.append(dict(user=user, old_rank=i, new_rank=j, rank_gain=i-j if i and j else None,
                            old_points=old_score, new_points=score, change=round(score-old_score, 2), by_kind=by_kind))
    def stats(board, users):
        kinds = sorted({k for counts in users.values() for k in counts})
        return dict(users=len(board), total=round(sum(v for _, v in board.values()), 2),
                    by_kind={k: sum(u[k] for u in users.values()) / 100 for k in kinds})
    audits = [r for r in new if r['kind'] == 'audit' and r.get('source', 'desk') == 'desk']
    return dict(before=stats(before, a), after=stats(after, b), changes=changes,
                complete=len({r['paper'] for r in audits if r.get('complete')}),
                partial=len({r['paper'] for r in audits if not r.get('complete')}))


def export(path, report):
    with path.open('w', encoding='utf-8-sig', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['账号', '原排名', '新排名', '上升名次', '原积分', '新积分', '积分变化', '审计分变化', '复核分变化', '推荐分变化'])
        for row in report['changes']:
            writer.writerow([row[k] for k in ('user', 'old_rank', 'new_rank', 'rank_gain', 'old_points', 'new_points', 'change')]
                            + [row['by_kind'].get(k, 0) for k in ('audit', 'peer', 'recommend')])


def recompute(write=False):
    state = ld.state()
    new = ld.current_credits(state)
    report = compare(ci.load('lean_credits.json', []), new)
    daily = ci.load('activity.json', {})
    users = activity.aggregate(daily.get('issue_dates', {}), state, new, strict=True)
    if {u: round(sum(days.values()), 2) for u, days in users.items()} != {
            row['user']: row['new_points'] for row in report['changes'] if row['new_points']}:
        raise ValueError('每日积分和新总榜不一致')
    if write:
        ld.save_scores(state, new)
        if daily.get('users') != users:
            daily.update(users=users, updated=datetime.now(activity.CN).strftime('%Y-%m-%d %H:%M'))
            (ci.DATA / 'activity.json').write_text(json.dumps(daily, ensure_ascii=False, separators=(',', ':')) + '\n',
                                                    encoding='utf-8')
    return dict(status='written' if write else 'preview', **report)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--csv', type=Path, help='保存新旧名次、分数和各分项的变化')
    parser.add_argument('--write', action='store_true', help='更新积分明细、排行榜、个人进度和每日得分')
    args = parser.parse_args()
    try:
        result = recompute(args.write)
        if args.csv:
            export(args.csv, result)
        print(json.dumps(result, ensure_ascii=False, indent=2))
    except (KeyError, ValueError, OSError) as e:
        print(json.dumps(dict(status='error', reason=str(e), next='请核对积分明细和日期后重试'), ensure_ascii=False))
        raise SystemExit(1)
