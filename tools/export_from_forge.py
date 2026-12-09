"""从 forge 工作树导出网站数据（维护者在本机运行）。
usage: python3 tools/export_from_forge.py <goldbach-bench 路径>
写 data/overview.json, papers.json, findings.json, records.json，复制 reports/ 和 scripts/；
data/tasks.json 只删掉已审完的论文，不重建（待领池归审计台所有）。
不会改动 claims.json / submissions.json / leaderboard.json（由 GitHub Actions 维护）。"""
import collections, glob, json, re, shutil, sys, time
from pathlib import Path

SRC = Path(sys.argv[1]).resolve()
OUT = Path(__file__).resolve().parents[1]
DATA = OUT / 'data'

# 内部流水线确认的 5 篇实质性问题：Lean 证伪 + Python 独立重算 + AI 对照原文（未经人工逐条核实）
FINDINGS = [
    dict(paper='2210.12249', sev='实质性', title='c-差分谱：主定理的计数公式算错',
         text='p=13、c=2 时，论文算出 2.5 个，实际是 2 个；测过的 108 个情形全部不对，算出来连整数都不是。根源是证明里椭圆曲线的点数差了 4。',
         script='v2210.py'),
    dict(paper='2111.11901', sev='实质性', title='自对偶 TGRS 码：Thm 4.6 的码不自对偶',
         text='Thm 4.6 声称构造出的码是自对偶的。在所有能直接算的 58 个情形里，一个都不是（码长 2 和 4；更大的参数算不动）。把符号反过来也一样，不是简单的笔误。',
         script='v2111.py'),
    dict(paper='2107.11599', sev='实质性', title='q 元二维 ZCAP：推论不成立，主构造的证明失效',
         text='把复数版构造改写成 q 元相位形式时，公式写错了。推论 1 在 68 万个小实例中有 42 万个不成立，q=2 也不成立；主构造的证明依赖它，因此失效。',
         script='v2107.py'),
    dict(paper='2503.09172', sev='实质性', title='LPNF（IEEE TIT 2026）：主定理有反例',
         text='K=35、K₁=41 时，方程有 3 个解，而定义要求最多 1 个；658 个小参数实例中有 24 个不成立。',
         script='v2503.py'),
    dict(paper='2603.04912', sev='实质性', title='增广 Zarankiewicz 数：Thm 6.1 的证明无效',
         text='Thm 6.1 用的构造违反了论文自己的定义。论文还说"不用退化边最多只能到 11"，实际能到 12。定理结论本身仍然成立，换一个构造就行。',
         script='v2603.py'),
]
# 核实进度（审计标准 docs）：lean 证伪 / python 独立重算 / version 核对 arXiv 最新版 / human 人工核实 / author 联系作者。
# 只有真的做了才改成 True，网站据此显示。
for _f in FINDINGS:
    _f.setdefault('checks', dict(lean=True, python=True, version=False, human=False, author=False))
SUBST = {f['paper'] for f in FINDINGS}

# 研究方向：按标题关键词归类（先匹配先得）
DIRECTIONS = [
    dict(id='seq', name='序列与密码函数', desc='差分谱、布尔函数、相关性、互补序列', color='#b3261e',
         pat=r'sequence|boolean|bent|nonlinear|differential|apn|cipher|crypt|correlation|walsh|s-box|zcz|complementary|ambiguity|spectrum'),
    dict(id='code', name='编码理论', desc='MDS 码、循环码、自对偶码、重量分布', color='#1f6f8b',
         pat=r'\bcodes?\b|coding|mds|reed|cyclic|self-dual|lcd|hull|decod|weight distribution|locally repairable|lrc'),
    dict(id='graph', name='图论与组合', desc='图、设计、拉姆齐与 Zarankiewicz 数、排列', color='#2e7d4f',
         pat=r'graph|design|combinator|matroid|hypergraph|ramsey|zarankiewicz|latin|tree|coloring|colouring|permutation|partition|extremal|set system|intersecting'),
    dict(id='nt', name='数论与代数', desc='素数、多项式、有限域、矩阵与群', color='#a86b00',
         pat=r'prime|polynomial|finite field|number|modular|group|ring|algebra|elliptic|character|gauss|quadratic|equation|matri|integer|inequalit|identity|sum'),
    dict(id='alg', name='算法与复杂度', desc='算法正确性、复杂度界、优化与博弈', color='#6b4fa0',
         pat=r'algorithm|complexity|np-|approximation|scheduling|optimi|learning|network|game|quantum|protocol|automat|language|computab'),
    dict(id='other', name='其他数学', desc='分析、几何、概率等', color='#5f6b64', pat=r'.'),
]


def topic(title):
    t = (title or '').lower()
    return next((d['id'] for d in DIRECTIONS if re.search(d['pat'], t)), 'other')


def jl(path):
    for line in open(path, encoding='utf-8'):
        try:
            yield json.loads(line)
        except Exception:  # noqa: BLE001
            pass


def main():
    refute = {}
    for f in glob.glob(str(SRC / '.tools/exp/refute/x*.refute.json')):
        r = json.load(open(f, encoding='utf-8'))
        refute[r.get('task')] = r
    ledger = [d for d in jl(SRC / 'forge/data/ledger.jsonl')
              if d.get('origin') == 'paper' and 'arxiv.org/abs/' in d.get('source', '')]
    meta = {m['arxiv']: m for m in json.load(open(SRC / '.tools/exp/sichuan_arxiv.json', encoding='utf-8'))}
    cache = OUT / 'tools/arxiv_titles_cache.json'
    for k, (ti, cat, y) in (json.loads(cache.read_text(encoding='utf-8')) if cache.exists() else {}).items():
        meta.setdefault(k, dict(arxiv=k, title=ti, sub=cat, year=y))

    papers = {}
    for f in sorted(glob.glob(str(SRC / 'forge/data/papers/*.json'))):
        if '.part' in f:
            continue
        d = json.load(open(f, encoding='utf-8'))
        pid = Path(f).stem
        papers[pid] = dict(id=pid, title=d.get('title', ''), statements=len(d.get('statements', [])),
                           proved=0, disproved=0, ours=0, pending=0, misprint=0, substantive=pid in SUBST, topic=topic(d.get('title', '')))
    records = []
    for d in ledger:
        pid = d['source'].rsplit('/', 1)[-1].split('v')[0]
        p = papers.get(pid)
        kind = d.get('kind')
        r = refute.get(d.get('task')) or {}
        status = kind
        if kind == 'disproved':
            v = r.get('manual_verdict') or r.get('verdict')
            if v in ('formalisation_error', 'suspect_formalisation'):
                status = 'ours'
            elif r.get('manual_kind') == 'misprint':
                status = 'misprint'
            elif pid in SUBST:
                status = 'substantive'
            else:
                status = 'pending_review'
        if p:
            if kind == 'proved':
                p['proved'] += 1
            elif status == 'ours':
                p['ours'] += 1
            elif status == 'misprint':
                p['misprint'] += 1
            elif kind == 'disproved':
                p['disproved'] += 1
                if status == 'pending_review':
                    p['pending'] += 1
        records.append(dict(paper=pid, kind=kind, status=status, name=d.get('name'),
                            informal=(d.get('informal') or '')[:300], at=(d.get('admitted_at') or '')[:16].replace('T', ' ')))
    records.sort(key=lambda x: x['at'], reverse=True)

    # 待领池归审计台所有（参与者推荐、侦察合并都写在这里），导出只把 AI4math 已审完的论文从池里拿掉，不重建
    audited = set(papers)
    tasks_path = DATA / 'tasks.json'
    tasks = json.loads(tasks_path.read_text(encoding='utf-8')) if tasks_path.exists() else []
    tasks = [t for t in tasks if t['id'] not in audited]

    for f in FINDINGS:
        f['paper_title'] = papers.get(f['paper'], {}).get('title', '')
    ov = dict(updated=time.strftime('%Y-%m-%d %H:%M'), papers=len(papers), statements=sum(p['statements'] for p in papers.values()),
              proved=sum(p['proved'] for p in papers.values()),
              disproved_total=sum(p['disproved'] + p['ours'] + p['misprint'] for p in papers.values()),
              ours=sum(p['ours'] for p in papers.values()), misprint=sum(p['misprint'] for p in papers.values()),
              pending_review=sum(p['pending'] for p in papers.values()), substantive=len(FINDINGS), open_tasks=len(tasks))
    DATA.mkdir(exist_ok=True)
    dump = lambda name, obj: (DATA / name).write_text(json.dumps(obj, ensure_ascii=False, indent=1), encoding='utf-8')
    dump('overview.json', ov)
    dump('papers.json', sorted(papers.values(), key=lambda p: (not p['substantive'], -p['disproved'], p['id'])))
    dump('findings.json', FINDINGS)
    dump('tasks.json', tasks)
    dump('records.json', records[:400])
    dirs = []
    for d in DIRECTIONS:
        ps = [p for p in papers.values() if p['topic'] == d['id']]
        dirs.append(dict(id=d['id'], name=d['name'], desc=d['desc'], color=d['color'], audited=len(ps),
                         open=sum(t['topic'] == d['id'] for t in tasks), issues=sum(p['substantive'] for p in ps),
                         pending=sum(p['pending'] for p in ps)))
    dump('directions.json', dirs)
    for name in ('claims.json', 'submissions.json', 'leaderboard.json'):
        if not (DATA / name).exists():
            dump(name, {} if name == 'claims.json' else [])
    (OUT / 'reports').mkdir(exist_ok=True)
    for pid in audited:
        src = SRC / f'.tools/goldbach-review/paper-reports/{pid}.md'
        if src.exists():
            txt = src.read_text(encoding='utf-8')
            txt = re.sub(r'`?/Users/[^`\s)]*`?', '', txt)  # 不公开本机路径
            (OUT / 'reports' / f'{pid}.md').write_text(txt, encoding='utf-8')
    (OUT / 'scripts').mkdir(exist_ok=True)
    for f in FINDINGS:
        s = SRC / '.tools/goldbach-review/paper-audit-checks/verify' / f['script']
        if s.exists():
            shutil.copy(s, OUT / 'scripts' / f['script'])
    print(json.dumps(ov, ensure_ascii=False))


if __name__ == '__main__':
    main()
