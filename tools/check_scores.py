#!/usr/bin/env python3
"""发布前逐人对账。python3 tools/check_scores.py 核对仓库，传入网站 data 目录则核对待发布文件。只读，不联网。"""
import argparse
import json
import sys
from datetime import datetime, timedelta
from pathlib import Path

import activity
import judge_votes
import lean_store
import web_data


def check(lean, credits, board, daily, bulletin, today):
    """从计分明细重算，不能只拿公告栏和它的来源 activity.json 互相比较。"""
    earned = activity.aggregate(daily.get('issue_dates', {}), lean, credits, strict=True)
    actual = daily['users']
    recent = bulletin['activity']['users']
    totals = {row['user']: row['points'] for row in board}
    if len(totals) != len(board):
        raise ValueError('贡献榜有重复账号')
    monday = today - timedelta(days=today.weekday())
    start, end = monday.isoformat(), today.isoformat()
    # 本周还没人得分时，公告栏会明确标出上周。两个时间段都要核对。
    since = (monday - timedelta(days=7)).isoformat()
    weekly = {}
    for user in sorted(earned.keys() | totals.keys() | actual.keys() | recent.keys()):
        days = earned.get(user, {})
        if round(sum(days.values()), 2) != totals.get(user, 0):
            raise ValueError(f'{user} 的贡献榜总分与计分明细不符')
        if days != actual.get(user, {}):
            raise ValueError(f'{user} 的每日得分与计分明细不符')
        visible = {d: v for d, v in recent.get(user, {}).items() if d >= since}
        if visible != {d: v for d, v in days.items() if d >= since}:
            raise ValueError(f'{user} 的公告栏得分与本周或上周的明细不符')
        if any(d > end for d in days):
            raise ValueError(f'{user} 有记到未来的分数')
        points = round(sum(v for d, v in days.items() if d >= start), 2)
        if points:
            weekly[user] = points
    return {'ok': True, 'from': start, 'to': end, 'scorers': len(earned), 'weekly': weekly}


def main(directory=None):
    data = Path(directory) if directory else activity.DATA

    def read(name):
        path = data / (name + '.json')
        return lean_store.load(path) if name == 'lean' else json.loads(path.read_text(encoding='utf-8'))

    try:
        bulletin = read('bulletin') if directory else web_data.bulletin(data)
        lean = read('lean')
        judge_votes.check_state(lean)
        result = check(lean, read('lean_credits'), read('leaderboard'), read('activity'),
                       bulletin, datetime.now(activity.CN).date())
    except (KeyError, TypeError, ValueError, AttributeError, OSError) as error:
        result = {'ok': False, 'reason': str(error), 'next': '核对计分明细和复核时间，重新生成每日得分及公告栏后再试'}
    print(json.dumps(result, ensure_ascii=False))
    return 0 if result['ok'] else 1


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', nargs='?', help='网站 data 目录，需包含生成的 bulletin.json')
    sys.exit(main(parser.parse_args().directory))
