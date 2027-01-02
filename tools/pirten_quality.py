"""只用仓库所有者刚核对的判卷汇总，保守计算一个批次最多能开几条会话。"""
import argparse
import json
import re
import sys
import time


STAGES = (1, 2, 4, 8, 16, 32)
MAX_AGE = 15 * 60
FIELDS = {'run', 'checked', 'passed', 'judged', 'pending', 'cap', 'previous', 'clean', 'window'}
PROJECT = r'equiv:(?:[0-9]{4}\.[0-9]{4,5}|[a-z-]+/[0-9]{7}):v[1-9][0-9]*'


def _unique(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError('重复字段')
    return record


def _stop(reason):
    return dict(ok=False, limit=0, reason=reason, next='保留断点，核对账号、额度和平台判卷后再算。')


def plan(raw, run, *, now=None, trial=None, recovery=False):
    """默认要求本批全未通过仍保住 90%。单篇试跑须另行点名授权。"""
    if not isinstance(raw, str) or len(raw) > 512:
        return _stop('缺少有效的判卷记录')
    try:
        q = json.loads(raw, object_pairs_hook=_unique)
    except (ValueError, RecursionError):
        return _stop('判卷记录格式不对')
    expected = FIELDS if trial is None else FIELDS | {'trial'}
    restart = trial is not None and isinstance(q, dict) and 'reviewed_429' in q
    if restart:
        expected = expected | {'reviewed_429', 'failed_run', 'cooldown_clear'}
        if (recovery or 'last_passed_run' in q or q.get('cooldown_clear') is not True
                or q.get('clean') is not False or type(q.get('reviewed_429')) is not int
                or type(q.get('run')) is not int or type(q.get('failed_run')) is not int
                or not 0 < q['failed_run'] < q['run']):
            return _stop('须单独确认同一编程通道已结案的限流失败和冷却解除')
    # 所有者核对平台判卷后，在本次单篇回执里注明同账号上一条合格任务的运行号。
    confirmed = trial is not None and isinstance(q, dict) and 'last_passed_run' in q
    if confirmed:
        expected = expected | {'last_passed_run', 'last_passed_channel'}
        if q.get('last_passed_channel') != ('recovery' if recovery else 'coding'):
            return _stop('上一条合格任务与所选通道不符')
        last = q['last_passed_run']
        if type(last) is not int or type(q.get('run')) is not int or not 0 < last < q['run']:
            return _stop('上一条合格任务的运行号无效')
    if (not isinstance(q, dict) or q.keys() != expected
            or any(type(q[k]) is not int or not 0 <= q[k] < 2**53 for k in FIELDS - {'clean'})):
        return _stop('判卷记录字段不对')
    if not q['run'] or str(q['run']) != run:
        return _stop('判卷记录不属于本次运行')
    now = int(time.time()) if now is None else now
    if not 0 <= now - q['checked'] <= MAX_AGE:
        return _stop('核对时间不对或已超过 15 分钟')
    if q['pending'] or (not restart and q['clean'] is not True):
        return _stop('上一批未全部判合格、质量下滑或出现过异常')
    p, j, window, previous = q['passed'], q['judged'], q['window'], q['previous']
    if (not 0 < p <= j or window not in (0, 50) or (window and j > window)
            or previous not in (0, *STAGES) or previous > p or not q['cap']):
        return _stop('判卷数、统计范围或并发档位不对')
    if confirmed and (previous != 1 or window != 0 or q['cap'] > 32 or 10 * p >= 9 * j):
        return _stop('低于 90% 的恢复观察只接受累计判卷和上次单路的合格记录')
    if recovery:
        # 平台已明确恢复单路的独立账号。固定单篇，不能用作主账号的替补或升档依据。
        if (not isinstance(trial, str) or trial != q.get('trial')
                or not re.fullmatch(rf'observe-recovery:{run}:[0-9a-f]{{40}}:{PROJECT}', trial)
                or not confirmed or previous != 1 or window != 0 or 10 * p >= 9 * j):
            return _stop('恢复观察需要单路账号、累计判卷和独立的单篇授权')
        return dict(ok=True, limit=1, trial=True, recovery=True, reason='独立账号单篇恢复观察',
                    next='核对恢复账号的独立掩码，遇到异常停止。不可切换账号续跑。')
    if trial is not None:
        if (not isinstance(trial, str) or trial != q['trial']
                or not re.fullmatch(rf'observe-coding:{run}:[0-9a-f]{{40}}:{PROJECT}', trial)):
            return _stop('单篇授权与本次运行、提交或论文不匹配')
        if restart:
            if (window or previous != 1 or q['cap'] > 32 or 10 * p >= 9 * j
                    or not 0 < q['reviewed_429'] < q['checked']):
                return _stop('限流后的人工重启只允许累计低于 90% 的单路首次试跑')
            return dict(ok=True, limit=1, trial=True, reviewed_429=q['reviewed_429'],
                        reason='上轮失败已结案，须再核对最近一条限流记录', next='仅限本次手动派发。异常立即停发。')
        if confirmed:
            return dict(ok=True, limit=1, trial=True, reason='单篇恢复，上一条已核对合格',
                        next='遇异常立即停止，等待本次判卷后再核对。')
        if previous != 1 or 10 * p < 9 * j:
            return _stop('仅限上次单路合格且当前通过率至少 90% 时试跑')
        lost = int(window != 0 and j == window)
        if 10 * (p - lost) >= 9 * (j + 1 - lost):
            return _stop('已有保底名额，请移除试跑授权并按常规观察')
        return dict(ok=True, limit=1, trial=True, reason='单篇试跑，未通过会跌破 90%',
                    next='本次只准开一个会话，遇到异常立即停，等平台判卷后重新核对。')
    cap = min(q['cap'], max(1, 2 * previous), 32 if 20 * p >= 19 * j else 16)
    for size in reversed(STAGES):
        # 滚动统计按最坏情况计算，假定被挤掉的每条都是合格会话。
        lost = max(0, j + size - window) if window else 0
        if size <= cap and 10 * (p - lost) >= 9 * (j + size - lost):
            return dict(ok=True, limit=size, reason='本批全未通过仍可保住 90%',
                        next='只做指定项目，逐条核对实际判卷后再决定下一批。')
    return _stop('再有一条未通过就无法保住 90%')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', required=True, help='本次工作流运行序号，从标准输入读取 JSON')
    parser.add_argument('--trial', help='仅单篇试跑时填对应的 observe-coding 授权全文')
    parser.add_argument('--recovery', action='store_true', help='仅用于官方确认已恢复单路的独立账号，须同时提供 --trial')
    args = parser.parse_args()
    result = plan(sys.stdin.read(513), args.run, trial=args.trial, recovery=args.recovery)
    print(json.dumps(result, ensure_ascii=False))
    sys.exit(0 if result['ok'] else 1)
