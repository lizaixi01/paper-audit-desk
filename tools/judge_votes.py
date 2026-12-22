"""在线取票、导入和发布前共用的定性规则。"""
LEVELS = ('笔误', '轻微', '实质性')
RETRY = '缺少第二家独立模型渠道，票源重复、缺失或票数与定性不符，请重试'


def family(provider, model):
    m = model.strip().lower().split('/')[-1].split(':')[0]
    if m in ('flash', 'flash_lite', 'flash-lite'):
        return 'google'
    for fam, prefixes in (
        ('alibaba', ('qwen', 'qwq')),
        ('meta', ('muse', 'llama')),
        ('stepfun', ('step',)),
        ('deepseek', ('deepseek',)),
        ('zai', ('glm',)),
        ('moonshot', ('kimi',)),
        ('minimax', ('minimax',)),
        ('openai', ('gpt', 'o3', 'o4')),
        ('anthropic', ('claude',)),
        ('google', ('gemini', 'gemma')),
    ):
        if any(m.startswith(k) for k in prefixes):
            return fam
    return provider.strip().lower()


def prefix(votes):
    """首个无效票之后的裁决也依赖该票，不能挪作第二票。"""
    keep, providers, models, families = [], set(), set(), set()
    for vote in votes:
        p = str(vote.get('provider') or '').strip().lower()
        m = str(vote.get('model') or '').strip().lower().split('/')[-1].split(':')[0]
        f = family(p, m)
        if (not p or not m or p in providers or m in models or f in families
                or vote.get('severity') not in LEVELS or len(keep) >= 3
                or (len(keep) == 2 and keep[0]['severity'] == keep[1]['severity'])):
            break
        providers.add(p)
        families.add(f)
        models.add(m)
        keep.append(vote)
    return keep


def validate(j, rejudge=False):
    votes = j.get('reasons') or []
    if not votes or prefix(votes) != votes:
        raise ValueError(RETRY)
    levels = [v['severity'] for v in votes]
    if ((len(votes) == 1 and (rejudge or levels[0] == '实质性'))
            or (len(votes) == 2 and levels[0] != levels[1])
            or sorted(levels, key=LEVELS.index)[len(levels)//2] != j.get('severity')):
        raise ValueError(RETRY)


def check_state(state):
    for cid, c in state['claims'].items():
        j = c.get('judge') or {}
        held = (c.get('judge_held') or {}).get('votes', [])
        try:
            if prefix(held) != held:
                raise ValueError(RETRY)
            if (j.get('legacy_unattributed') and j.get('severity') == '笔误'
                    and len(j.get('reasons', [])) == 1 and j['reasons'][0]['severity'] == '笔误'):
                continue
            if j and not (j.get('independence_pending') and not j.get('passed') and not j.get('reasons')):
                validate(j)
        except ValueError as e:
            raise ValueError(f'{cid} {e}') from e


if __name__ == '__main__':
    import json
    import lean_desk

    try:
        check_state(lean_desk.state())
    except ValueError as error:
        print(json.dumps(dict(ok=False, reason=str(error), next='保留有效首票，重新请求独立模型'), ensure_ascii=False))
        raise SystemExit(1)
    print(json.dumps(dict(ok=True)))
