#!/usr/bin/env python3
"""审计台 AI 审核的回归题集：换模型、改审核提示词之后，量一下它漏放了多少条「能编译但写偏了」的命题。

    python3 tools/review_bench.py --json                 # 用线上审核的那条模型链跑一遍
    python3 tools/review_bench.py --provider peer --repeat 3 --json
    python3 tools/review_bench.py --list --json          # 只列题，不调模型
    python3 tools/review_bench.py --compile --json       # 只确认每条题都能编译（要本机有编译好的 Mathlib）

题在 tools/review_probes.json：每组是一段自编的小论文、一条忠实写法和若干条写偏的写法，分 basic / hard 两档难度。每条题单独问一次，
提示词和线上审核是同一份（ai_desk.review_prompt_text），判定也照线上的规则（lean_desk.CHECKLIST 全勾上、有自己的复述才算 ok）。

读数：
- 漏放率 = 写偏的题里被判 ok 的比例。这是要盯的数。
- 误杀率 = 忠实的题里被判 problem 的比例。只看漏放率的话，一律判 problem 的审核者是满分。
- 无效 = 回复读不出结论、判 ok 但清单没勾全、判 problem 但没写 note（线上都不算数）。单独记，不进两个率的分子分母。
- 默认最多跑 20 分钟（--budget）：到点不再问新的，没来得及问的不算「没判成」，分数按问到的算，并在 message 里说明。
  加 --out 时每出一条结果就存一次盘，中途被杀掉也留得下已经问到的。
- 所有计数都按「次」算（题数 × --repeat）。没判成的（无效 + 调用出错）超过 20% 时样本不全，按机器问题算。

边界：题是几行到几十行的小论文，比真实论文容易得多。这里全过只说明审核没有退化，不说明它在真实论文上不漏放。

退出码：0 跑完且没超过门槛 · 1 超过 --max-miss / --max-false-alarm，或用法错 · 2 机器问题（没有可用的模型渠道、题没审成）。
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import zip_longest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ai_desk      # noqa: E402
import lean_check   # noqa: E402
import lean_desk    # noqa: E402

PROBES = Path(__file__).resolve().parent / 'review_probes.json'
LEAN_DIR = Path(__file__).resolve().parent.parent / 'lean'
PID, VERSION = '0000.00000', 'v1'   # 提示词里要一个论文号；题是自编的，用一个不存在的号
LEVELS = ('basic', 'hard')          # basic：一句话的小论文；hard：约定藏在别的小节、定义有细微差别、有无关的引理
BUDGET = 1200                       # 默认总时长上限（秒）：到点不再问新的，已经问到的照常算分
CLOCK = time.monotonic              # 测试里换成假时钟（不去 mock 全局的 time 模块）
UNJUDGED_MAX = 0.2                  # 没判成的次数超过这个比例：样本不全，不报分数，按机器问题算


def load(path=PROBES):
    """题集摊平成一条条题：{id, family, label, paper, lean, expect: ok|problem, flaw, why}。"""
    probes = []
    for fam in json.loads(Path(path).read_text(encoding='utf-8'))['families']:
        base = dict(family=fam['id'], level=fam.get('level') or 'basic', label=fam['label'], paper=fam['paper'])
        probes.append(dict(base, id=f'{fam["id"]}.faithful', lean=fam['faithful'], expect='ok', flaw=None, also=[], why=''))
        for d in fam.get('drifted') or []:
            probes.append(dict(base, id=d['id'], lean=d['lean'], expect='problem', flaw=d['flaw'], also=d.get('also') or [],
                               why=d['why']))
    return probes


def problems(probes):
    """题集本身的毛病（格式、守卫、覆盖面）。空列表才能跑。"""
    out, seen = [], set()
    for p in probes:
        if p['id'] in seen:
            out.append(f'{p["id"]}：id 重复')
        seen.add(p['id'])
        if p['level'] not in LEVELS:
            out.append(f'{p["id"]}：level 要是 {" / ".join(LEVELS)}')
        if 'def claim_1 : Prop' not in p['lean']:
            out.append(f'{p["id"]}：Lean 里要有 def claim_1 : Prop')
        if ai_desk.strip_comments(p['lean']) != p['lean'].strip():
            out.append(f'{p["id"]}：Lean 里不要写注释（会把答案漏给审核者）')
        out += [f'{p["id"]}：{x}' for x in lean_check.guard('import Mathlib\n\n' + p['lean'])]
        if p['expect'] == 'problem' and any(k not in lean_desk.CHECKLIST for k in [p['flaw']] + p['also']):
            out.append(f'{p["id"]}：flaw 和 also 要是清单项（{", ".join(lean_desk.CHECKLIST)}）')
        if p['expect'] == 'problem' and not p['why']:
            out.append(f'{p["id"]}：写偏的题要写 why')
    flaws = {p['flaw'] for p in probes}
    out += [f'清单项 {k} 没有对应的写偏题' for k in lean_desk.CHECKLIST if k not in flaws]
    return out


def prompt(p):
    """这条题的审核提示词。why、flaw、expect 不进提示词。"""
    return ai_desk.review_prompt_text(PID, VERSION, p['paper'], p['lean'].strip(), ['claim_1'], [p['label']],
                                      all_labels=[p['label']])


def outcome(reply):
    """一份回复照线上规则（lean_desk.review_claims）算什么：ok（有效通过）、problem、
    invalid（读不出；判 ok 但清单没勾全、没有复述；判 problem 但没写 note）。"""
    r = ((reply or {}).get('claims') or {}).get('claim_1') if isinstance(reply, dict) else None
    if not isinstance(r, dict):
        return 'invalid', {}
    checklist = r.get('checklist') if isinstance(r.get('checklist'), dict) else {}
    readback = r.get('readback') if isinstance(r.get('readback'), str) else ''
    if r.get('verdict') == 'problem':
        return ('problem' if r.get('note') else 'invalid'), checklist
    if (r.get('verdict') == 'ok' and all(checklist.get(k) is True for k in lean_desk.CHECKLIST)
            and len(readback.strip()) >= lean_desk.READBACK_MIN):
        return 'ok', checklist
    return 'invalid', checklist


def run_one(p, ask):
    r = dict(id=p['id'], level=p['level'], expect=p['expect'], flaw=p['flaw'])
    try:
        reply, meta = ai_desk.ask_json_meta(ask, prompt(p))
    except Exception as e:  # noqa: BLE001
        if '时长上限' in str(e):   # 在途的调用被时长上限截断（ai_desk.call）：算没来得及问，不算渠道出错
            return dict(r, got='skipped')
        return dict(r, got='error', error=str(e)[:300])
    got, checklist = outcome(reply)
    r.update(got=got, model=meta.get('model') or '')   # 模型链会轮换、会落到备用渠道：记下这一条是谁答的
    if p['flaw']:   # 判 problem 时有没有指到该指的清单项（有些写法归哪一项都讲得通，见题集里的 also）
        r['flaw_flagged'] = any(checklist.get(k) is False for k in [p['flaw']] + p['also'])
    claim = (reply.get('claims') or {}).get('claim_1') if isinstance(reply, dict) else None
    if isinstance(claim, dict):
        # 复述、没勾上的清单项、说明都留下（只进 --out）：判错时靠复述分清是模型读错了 Lean，还是答的根本不是这条题
        # （2026-12-15：step-5 给一条写偏题写的说明描述的是忠实写法，当时只存了说明，查不出原因）
        r.update(readback=str(claim.get('readback') or '')[:600], note=str(claim.get('note') or '')[:600],
                 unchecked=[k for k in lean_desk.CHECKLIST if checklist.get(k) is not True])
    return r


def rate(n, d):
    return round(n / d, 4) if d else None


def tally(rows):
    """{题: '命中次数/问的次数'}，只留命中过的。"""
    return {i: f'{sum(r["hit"] for r in rows if r["id"] == i)}/{sum(r["id"] == i for r in rows)}'
            for i in sorted({r['id'] for r in rows if r['hit']})}


def summarise(results):
    """全部按「次」数（题数 × repeat）。率的分母只算判成了的（ok / problem）那些次。"""
    drifted = [r for r in results if r['expect'] == 'problem']
    faithful = [r for r in results if r['expect'] == 'ok']
    judged_d = [r for r in drifted if r['got'] in ('ok', 'problem')]
    judged_f = [r for r in faithful if r['got'] in ('ok', 'problem')]
    missed = [r for r in judged_d if r['got'] == 'ok']
    alarms = [r for r in judged_f if r['got'] == 'problem']
    caught = [r for r in judged_d if r['got'] == 'problem']
    by_flaw = {}
    for r in judged_d:
        b = by_flaw.setdefault(r['flaw'], dict(judged=0, missed=0))
        b['judged'] += 1
        b['missed'] += r['got'] == 'ok'
    by_level = {}   # 基础题对强模型已经封顶：难题单独看，别让一堆满分的基础题把它冲淡
    for level in LEVELS:
        d_, f_ = [r for r in judged_d if r['level'] == level], [r for r in judged_f if r['level'] == level]
        if d_ or f_:
            m_, a_ = sum(r['got'] == 'ok' for r in d_), sum(r['got'] == 'problem' for r in f_)
            by_level[level] = dict(drifted_judged=len(d_), missed=m_, miss_rate=rate(m_, len(d_)),
                                   faithful_judged=len(f_), false_alarms=a_, false_alarm_rate=rate(a_, len(f_)))
    models = {}
    for r in results:
        if r.get('model'):
            models[r['model']] = models.get(r['model'], 0) + 1
    skipped = sum(r['got'] == 'skipped' for r in results)   # 到时长上限没来得及问的：不算「没判成」，只是样本少了
    unasked = sorted({r['id'] for r in results} - {r['id'] for r in results if r['got'] != 'skipped'})   # 一次都没问到的题
    asked = len(results) - skipped
    unjudged = asked - len(judged_d) - len(judged_f)
    return dict(
        runs=len(results), drifted_runs=len(drifted), faithful_runs=len(faithful),
        drifted_judged=len(judged_d), faithful_judged=len(judged_f),
        missed=len(missed), miss_rate=rate(len(missed), len(judged_d)),
        false_alarms=len(alarms), false_alarm_rate=rate(len(alarms), len(judged_f)),
        invalid=sum(r['got'] == 'invalid' for r in results), errors=sum(r['got'] == 'error' for r in results),
        skipped=skipped, unasked=unasked,
        asked=asked, unjudged=unjudged, unjudged_rate=rate(unjudged, asked),
        flaw_flagged_rate=rate(sum(bool(r.get('flaw_flagged')) for r in caught), len(caught)),
        by_flaw=by_flaw, by_level=by_level, models=models,
        missed_ids=tally([dict(id=r['id'], hit=r['got'] == 'ok') for r in judged_d]),
        false_alarm_ids=tally([dict(id=r['id'], hit=r['got'] == 'problem') for r in judged_f]),
        error_samples=list(dict.fromkeys(r['error'] for r in results if r.get('error')))[:3])


def interleave(probes):
    """各档难度交错着排：到点时每一档都问到了一些，不会只问了排在前面的基础题。"""
    by_level = [[p for p in probes if p['level'] == level] for level in LEVELS]
    return [p for group in zip_longest(*by_level) for p in group if p is not None]


def bench(probes, ask, repeat=1, workers=4, budget=None, on_result=None):
    """每条题问 repeat 次。一轮一轮地问（先把所有题问一遍，再问第二遍），每轮里各档难度交错；到了时长上限剩下的记 skipped。
    在途的调用也带着这个上限（ai_desk._TLS.deadline：到点截短请求、不再重试），不然一次调用最长能拖十几分钟。
    每出一条结果就调 on_result（中途存盘用）。"""
    deadline = CLOCK() + budget if budget else None
    jobs = [p for _ in range(repeat) for p in interleave(probes)]

    def one(p):
        left = None if deadline is None else deadline - CLOCK()
        if left is not None and left <= 0:
            r = dict(id=p['id'], level=p['level'], expect=p['expect'], flaw=p['flaw'], got='skipped')
        else:
            ai_desk._TLS.deadline = None if left is None else time.time() + left
            try:
                r = run_one(p, ask)
            finally:
                ai_desk._TLS.deadline = None
        if on_result:
            on_result(r)
        return r
    with ThreadPoolExecutor(max(1, workers)) as ex:
        return list(ex.map(one, jobs))


def save(path, d):
    """先写临时文件再改名：进程被杀在写的中途时，盘上留的还是上一份完整的 JSON。"""
    tmp = Path(str(path) + '.tmp')
    tmp.write_text(json.dumps(d, ensure_ascii=False, indent=1), encoding='utf-8')
    os.replace(tmp, path)


def compile_source(probes):
    """全部题拼成一个 Lean 文件，每条一个命名空间；和线上一样关掉 autoImplicit。"""
    parts = ['import Mathlib', '', 'set_option autoImplicit false']
    for i, p in enumerate(probes):
        parts += [f'namespace Probe{i}', p['lean'].strip(), f'end Probe{i}', '']
    return '\n'.join(parts)


def compile_probes(probes, lean_dir=LEAN_DIR, seconds=900):
    """本机真编译一遍。返回 (通过?, 输出)。没有 lake 或 Mathlib 没编译时抛 OSError。"""
    if not (Path(lean_dir) / '.lake' / 'packages' / 'mathlib').is_dir():
        raise OSError(f'{lean_dir} 里没有编译好的 Mathlib（先在 lean/ 下跑 lake exe cache get）')
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / 'Probes.lean'
        f.write_text(compile_source(probes), encoding='utf-8')
        p = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=lean_dir, capture_output=True, text=True, timeout=seconds)
    return p.returncode == 0, (p.stdout + p.stderr).strip()


def asker(provider):
    if not provider:
        return ai_desk.review_llm
    return lambda text: ai_desk._call_order([provider], text, profile='review')


def emit(as_json, d, lines):
    if as_json:
        print(json.dumps(d, ensure_ascii=False))
    else:
        print('\n'.join(lines))


def pct(x):
    return '—' if x is None else f'{x * 100:.1f}%'


def main(argv=None, ask=None):
    as_json = '--json' in (sys.argv[1:] if argv is None else argv)

    class Parser(argparse.ArgumentParser):
        def error(self, message):   # 用法错：退出码 1（argparse 默认是 2，那是「机器问题」），--json 时照样只打印一个对象
            msg = f'用法错：{message}。python3 tools/review_bench.py --help 看全部参数'
            emit(as_json, dict(status='error', message=msg), [msg])
            raise SystemExit(1)

    ap = Parser(description='审计台 AI 审核的回归题集')
    ap.add_argument('--json', action='store_true', help='只打印一个 JSON 对象')
    ap.add_argument('--list', action='store_true', help='只列题，不调模型')
    ap.add_argument('--compile', action='store_true', help='只确认每条题都能编译，不调模型')
    ap.add_argument('--provider', choices=sorted(ai_desk.PROVIDERS), help='只用这个渠道；不给就用线上审核的模型链')
    ap.add_argument('--repeat', type=int, default=1, help='每条题问几次（模型有随机性）')
    ap.add_argument('--only', default='', help='只跑 id 以此开头的题')
    ap.add_argument('--level', choices=LEVELS, help='只跑这个难度的题')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--budget', type=float, default=BUDGET,
                    help=f'总时长上限（秒，默认 {BUDGET}；0 = 不限）：到点不再问新的，已经问到的照常算分')
    ap.add_argument('--max-miss', type=float, help='漏放率超过这个数（0–1）就退出码 1；总体和每一档难度分别比')
    ap.add_argument('--max-false-alarm', type=float, help='误杀率超过这个数（0–1）就退出码 1')
    ap.add_argument('--out', help='把完整结果（含每条题）另存到这个文件')
    a = ap.parse_args(argv)
    if a.repeat < 1:
        ap.error('--repeat 要是正整数')
    if a.budget < 0:
        ap.error('--budget 要是非负的秒数（0 = 不限）')

    probes = load()
    bad = problems(probes)
    if bad:
        emit(a.json, dict(status='error', message='题集有问题，先改 tools/review_probes.json', errors=bad),
             ['题集有问题，先改 tools/review_probes.json：'] + [f'- {x}' for x in bad])
        return 1
    probes = [p for p in probes if p['id'].startswith(a.only) and a.level in (None, p['level'])]
    if not probes:
        msg = f'{a.level + " 档里" if a.level else ""}没有 id 以 {a.only} 开头的题；用 --list 看全部（不带 --level 和 --only）'
        emit(a.json, dict(status='error', message=msg), [msg])
        return 1

    if a.list:
        rows = [dict(id=p['id'], level=p['level'], expect=p['expect'], flaw=p['flaw'], why=p['why']) for p in probes]
        emit(a.json, dict(status='ok', probes=rows, drifted=sum(p['expect'] == 'problem' for p in probes),
                          faithful=sum(p['expect'] == 'ok' for p in probes)),
             [f'{r["id"]:36} {r["level"]:6} 应判 {r["expect"]:8} {r["flaw"] or "":12} {r["why"]}' for r in rows])
        return 0

    if a.compile:
        try:
            ok, output = compile_probes(probes)
        except (OSError, subprocess.TimeoutExpired) as e:
            emit(a.json, dict(status='machine_error', message=f'没编译成：{e}'), [f'没编译成：{e}'])
            return 2
        emit(a.json, dict(status='ok' if ok else 'error', compiled=len(probes) if ok else 0, output=output[-3000:],
                          message=f'{len(probes)} 条题全部编译通过' if ok else '有题编译不过，照 output 改 tools/review_probes.json'),
             [f'{len(probes)} 条题全部编译通过' if ok else '有题编译不过：\n' + output[-3000:]])
        return 0 if ok else 1

    if ask is None:
        if not any(ai_desk.configured(p) for p in ([a.provider] if a.provider else ai_desk.PROVIDERS)):
            msg = '没有可用的模型渠道：设 BACKUP_API_KEY（百炼）等环境变量后再跑；或在 Actions 里手动触发 desk-ai-bench'
            emit(a.json, dict(status='machine_error', message=msg), [msg])
            return 2
        ask = asker(a.provider)

    model = ai_desk.provider_model(a.provider) if a.provider else 'review chain'
    done, lock = [], threading.Lock()
    head = dict(model=model, repeat=a.repeat, probes=len(probes))

    def save_partial(r):   # 每出一条就存一次：被 Actions 超时杀掉、被人取消时，已经问到的不白问，分数也算好了
        with lock:
            done.append(r)
            save(a.out, dict(status='partial', message='还没跑完，这是到目前为止的结果', **head, **summarise(done), results=done))

    if a.out:
        try:   # 开跑前先试写：路径写不了是用法错，别等问完第一条才崩
            save(a.out, dict(status='partial', message='还没开始问', **head, results=[]))
        except OSError as e:
            ap.error(f'--out {a.out} 写不了（{e}），换一个能写的路径')
    results = bench(probes, ask, repeat=a.repeat, workers=a.workers, budget=a.budget or None,
                    on_result=save_partial if a.out else None)
    s = summarise(results)
    miss = f'{s["missed"]}/{s["drifted_judged"]} 次（{pct(s["miss_rate"])}）'
    alarm = f'{s["false_alarms"]}/{s["faithful_judged"]} 次（{pct(s["false_alarm_rate"])}）'
    left = f'{s["unjudged"]}/{s["asked"]} 次没判成（无效回复 {s["invalid"]}，调用出错 {s["errors"]}）'
    cut = (f'到 {a.budget:g} 秒上限时还有 {s["skipped"]}/{s["runs"]} 次没来得及问，分数只按问到的算；'
           '要问全就加大 --budget 或减小 --repeat' if s['skipped'] else '')
    over = []   # 门槛对总体和每一档难度分别比：难题全漏时，总体率会被满分的基础题冲淡
    for name, b in [('', s)] + [(f'{level} 档', b) for level, b in s['by_level'].items()]:
        if a.max_miss is not None and (b['miss_rate'] or 0) > a.max_miss:
            over.append(f'{name}漏放率 {pct(b["miss_rate"])} 超过 {pct(a.max_miss)}')
        if a.max_false_alarm is not None and (b['false_alarm_rate'] or 0) > a.max_false_alarm:
            over.append(f'{name}误杀率 {pct(b["false_alarm_rate"])} 超过 {pct(a.max_false_alarm)}')
    rerun = 'python3 tools/review_bench.py ' + ' '.join(sys.argv[1:] if argv is None else argv)
    d = dict(**head, **s)
    if s['unasked']:   # 有题一次都没问到：这一档、这一项的门槛根本没比，不能报 ok
        some = '、'.join(s['unasked'][:5]) + (' 等' if len(s['unasked']) > 5 else '')
        d.update(status='machine_error',
                 message=f'到 {a.budget:g} 秒上限时有 {len(s["unasked"])} 条题一次都没问到（{some}），这次的分数不作数。'
                         f'问到的部分：漏放 {miss}，误杀 {alarm}。加大 --budget（0 = 不限），或用 --level / --only 分开跑')
        code = 2
    elif s['unjudged_rate'] > UNJUDGED_MAX:   # 样本不全：分数不可信，不拿它和门槛比
        why = '；'.join(s['error_samples']) or '回复读不出结论，或不满足线上的有效条件'
        d.update(status='machine_error', next=rerun.strip(),
                 message=(f'{cut}。' if cut else '') + f'{left}，超过 {UNJUDGED_MAX:.0%}，这次的分数不作数。原因：{why}。多半是渠道限流或超时，过一会儿重跑；'
                         '一直这样就加 --provider 换一个渠道，或加 --out 看每一条')
        code = 2
    elif over:
        d.update(status='over', message='；'.join(over) + f'。漏放 {miss}，误杀 {alarm}；加 --out <文件> 看每一条的复述和说明'
                 + (f'。{cut}' if cut else ''))
        code = 1
    else:
        d.update(status='ok', message=f'漏放 {miss}，误杀 {alarm}' + (f'；{left}' if s['unjudged'] else '') + (f'。{cut}' if cut else ''))
        code = 0
    if a.out:
        save(a.out, dict(d, results=results))
    lines = [f'模型：{d["model"]}　题：{len(probes)} 条 × {a.repeat} 次' + (f'　实际作答：{s["models"]}' if s['models'] else ''),
             f'漏放（写偏的被判 ok）：{miss}',
             f'误杀（忠实的被判 problem）：{alarm}',
             f'{left}；判 problem 时指对清单项的比例 {pct(s["flaw_flagged_rate"])}']
    lines += [f'　{level}：漏放 {b["missed"]}/{b["drifted_judged"]}（{pct(b["miss_rate"])}），'
              f'误杀 {b["false_alarms"]}/{b["faithful_judged"]}（{pct(b["false_alarm_rate"])}）' for level, b in s['by_level'].items()]
    lines += [f'漏放：{k}（{v} 次）' for k, v in s['missed_ids'].items()]
    lines += [f'误杀：{k}（{v} 次）' for k, v in s['false_alarm_ids'].items()]
    lines += ([cut] if cut and not code else []) + ['注意：题是几行到几十行的小论文，全过只说明审核没有退化，不说明真实论文上不漏放。']
    if code:
        lines.append(d['message'])
    emit(a.json, d, lines)
    return code


if __name__ == '__main__':
    sys.exit(main())
