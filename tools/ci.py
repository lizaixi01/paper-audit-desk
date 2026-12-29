"""GitHub Actions 用的审计台后端（没有服务器，状态都在 data/*.json 里）。
  python3 tools/ci.py claim            领取：读 ISSUE_* 环境变量，写 data/claims.json
  python3 tools/ci.py add              推荐论文：标题 add <arXiv 编号或 DOI>，查重后登记到 data/proposals.json，DOI 缺全文时自动重试，
                                       审计台 AI 判断能用 Lean 审计才进待领池（tools/ai_desk.py screen）
  python3 tools/ci.py rerun <dir>      复跑：从提交里取出脚本，在无权限的 job 里逐个运行，结果写 <dir>/rerun.json
  python3 tools/ci.py record <dir>     记录：把提交和复跑结果写进 data/submissions.json
  python3 tools/ci.py review           维护者裁决：评论 /accept 标签列表 或 /reject（只在有争议时需要）
  python3 tools/ci.py expire           过期：超过 LEASE_HOURS 没提交的领取自动释放，并重算全部状态

审核规则（不需要人工）：
  复跑和提交不一致 → 退回，不计分，可以改了再交。
  复跑一致、没有 fail → 自动通过，1 分。
  有 fail → （停收前）这篇论文重新开放为「交叉复核」：另一个人领取，按原文独立重写脚本，对这些结论给出 pass/fail。
            Python 停收后交叉复核没人能做了（CROSS_CHECK_OPEN = False）：等复核的论文直接结案，单人 fail 不确认。
            两个不同的人都判 fail 的结论记为「交叉一致」，严重程度取两人里较轻的一档，两人都按这一档计分；
            交叉一致只是线索，要经 Lean 核实才在网站上算「确认」（见 AUDIT_STANDARD.md）。
            每篇最多 MAX_AUDITORS 人；满员后仍只有一人判 fail 的结论不确认（宁可漏报）。
  Lean 分的倍数见 fame（√引用数 ÷ 3，1～50，里程碑论文保底 20）；BOUNTY 只用于旧的线索分（权重 0）。
  推荐：现在的推荐分是 LEAN_POINTS['recommend']（别人审完这篇或找到实质性问题才给，见 lean_desk.credits）。
        OLD_RECOMMEND_POINTS 是 Python 时期的旧规则，只进 clue_points 作历史记录，权重 0，不进总分。
所有命令把要回复给用户的话写到 comment.md；成功的结果另写 comment.quiet，机器人改写进 issue 正文，不发评论、不发邮件。"""
import ast, json, os, re, shlex, subprocess, sys, time, urllib.error, urllib.request
from datetime import datetime, timedelta, timezone
from functools import lru_cache
from pathlib import Path

if __package__:
    from .desk import beijing_time
else:
    from desk import beijing_time

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
LEASE_HOURS = 24
# 质量闸门：最近 QUALITY_WINDOW 条被审计台 AI 审过的命题里，判 problem 的超过一半（且至少审过 QUALITY_MIN 条），
# 同时只能有 LOW_QUALITY_CAP 篇「还没有命题过审」的论文（领取中的也算），先改好重交再领新的
QUALITY_WINDOW, QUALITY_MIN, LOW_QUALITY_CAP, QUALITY_PER_PAPER, MAX_UNSOLVED_PAPERS = 30, 10, 5, 5, 10
MAX_AUDITORS = 3
CROSS_CHECK_OPEN = False   # Python 审计 2026-12-10 停收，交叉复核也做不了了
POINTS = {'实质性': 10, '轻微': 3, '笔误': 1}
MILD_FIRST = ['笔误', '轻微', '实质性']
PENDING_POINTS = 1
BOUNTY = [(100, 3), (50, 2)]  # 引用数至少这么多 → 确认问题的分数乘以这个倍数
OLD_RECOMMEND_POINTS = 5  # Python 时期的推荐分：只进 clue_points，权重 0；现在的推荐分见 LEAN_POINTS['recommend']
# 命题状态码的白话（机器人回复里跟在状态码后面）。tools/desk.py 有同一份 CLAIM_STATUS，test_desk 核对两边一致。
# refuted 没确认前只说「按这份 Lean 写法不成立」，不说论文错了（AUDIT_STANDARD：Lean 确认才算）。
STATUS_ZH = {
    'pending': '等复核。新提交要有独立第二版、Lean 等价和审计台 AI 对两版的原文核对，旧提交按原流程处理',
    'disputed': '审核没通过（原因见 why），照 why 改好后重交',
    'frozen': '审核通过，Lean 写法定下来了；还没人证明它成立，也没人推翻它',
    'proved': '已证明成立：有 Lean 证明，按这份 Lean 写法这条结论成立',
    'refuted': '已被推翻：有 Lean 反例，按这份 Lean 写法这条结论不成立；'
               '还要有独立的第二版证明两版等价，并通过自动关卡（定性、核对版本、重算），才算 Lean 确认的问题',
    'retired': '已作废，不再算数',
    'second': '别人照原文盲写的第二版，只用来和原版对照',
}
MAX_ADDS_PER_DAY = 100  # 普通账号每个北京时间自然日的上限，防止把待审区刷满
# Lean 分（L2，见 AUDIT_STANDARD.md 和 docs/LEAN_PROCESS.md）：比线索分严格，按件计。明细在 data/lean_credits.json。
LEAN_POINTS = dict(
    # 审计、复核以 10 条独立主结论为基准，乘 √(主结论数/10)、原有知名度倍数和有效完成比例。
    audit=20,
    main=30,            # 证出论文的主定理（审计台 AI 指出哪条是主定理；证明要过第二版等价）
    problem=30,         # 找到论文的错：自己写的命题被确认有问题（冻结 + 自己的 Lean 反例 + 别人盲写的第二版证明等价）
    problem_misprint=5, # 找到错的基础档：Lean 确认后、定性之前先记这档；判为笔误或轻微就停在这档，判为实质性补到 problem（只升不降）
    peer=10,            # 独立盲写并核验，按已验收的原文结论份额给分
    recommend=5,        # 推荐：你推荐的论文被别人审完，或被别人找到实质性问题（每篇一次；只有推荐人自己做出来的不算）
)
# 指出别人的形式化写错了（misformal 被采纳、命题作废）：核对形式化交给审计台 AI 的审核、第二版和等价，2026-12-13 起不再计分。
# 之前的报告（以报告时间为准，北京时间 2026-12-13 零点以前）保留旧分，显示为「指出形式化写错（旧）」；报告照收，只是不加分。
CORRECT_POINTS = 15
CORRECT_UNTIL = '2026-12-12T16:00:00Z'
FAME_MAX = 50           # 知名度倍数上限（22,500 次引用封顶）
LANDMARK_FAME = 20      # 里程碑论文保底倍数（高引按实际更高算）
# 贡献榜认的分项：现在的规则，加上旧规则的分项（早期记录和以前的明细仍按原样显示）
LEAN_KINDS = set(LEAN_POINTS) | {'correct', 'formalise', 'prove', 'review', 'equiv', 'refute', 'second', 'found', 'refute_misprint', 'second_misprint', 'found_misprint'}
STATUSES = {'pass', 'fail', 'untestable'}
KINDS = {'théorème': 'theorem', 'theoreme': 'theorem', 'lemme': 'lemma', 'corollaire': 'corollary',
         'theorem': 'theorem', 'thm': 'theorem', 'lemma': 'lemma', 'lem': 'lemma', 'proposition': 'proposition',
         'prop': 'proposition', 'corollary': 'corollary', 'cor': 'corollary', 'example': 'example', 'ex': 'example',
         'definition': 'definition', 'def': 'definition', 'conjecture': 'conjecture', 'remark': 'remark',
         'table': 'table', 'figure': 'figure', 'algorithm': 'algorithm', 'construction': 'construction',
         'claim': 'claim', 'observation': 'observation', 'equation': 'equation', 'eq': 'equation', 'eqs': 'equation'}
CORE_KINDS = {'theorem', 'lemma', 'proposition', 'corollary'}
NON_CORE_TOKENS = {k for k, v in KINDS.items() if v not in CORE_KINDS} | {
    'fact', 'property', 'reduction', 'section', 'appendix', 'sublemma', 'scholium', 'notation', 'assumption', 'hypothesis',
}


def is_core_result(label):
    """覆盖率只认四类带编号主结论（Theorem / Lemma / Proposition / Corollary），
    排除 Example / Remark / Observation / Fact / Claim / Reduction / Equation / Section / Appendix 等。"""
    for tok in re.findall(r'[a-zéè]+', str(label or '').lower()):
        if tok in NON_CORE_TOKENS:
            return False
        if tok in KINDS:
            return KINDS[tok] in CORE_KINDS
    return False


def core_results(labels):
    """从清点结果里只保留四类主结论。"""
    return [r for r in (labels or []) if is_core_result(r)]


def load(name, default):
    p = DATA / name
    if name == 'lean.json':
        import lean_store
        return lean_store.load(p, default)
    return json.loads(p.read_text(encoding='utf-8')) if p.exists() else default


def save(name, obj):
    if name == 'lean.json':
        import lean_store
        lean_store.save(DATA / name, obj)
    else:
        (DATA / name).write_text(json.dumps(obj, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')


MENTION = re.compile(r'(```.*?```|`[^`\n]*`|<!--.*?-->)|(?<![A-Za-z0-9_@/.=])@([A-Za-z0-9][A-Za-z0-9-]{0,38})(?![A-Za-z0-9_@])', re.S)


def no_mentions(text):
    """机器人发出去的话里不能 @ 人：@ 会给对方发邮件。`@名字` 换成反引号里的名字；代码、隐藏的 JSON 不动。"""
    return MENTION.sub(lambda m: m.group(1) or f'`{m.group(2)}`', text)


def say(text, quiet=False):
    """quiet=True 用于成功的结果：机器人把它追加到 issue 正文末尾，而不是发评论。
    改正文不发通知，大家就不会因为每次领取、提交成功都收到邮件；出错、被拒才发评论（会发邮件）。"""
    text = no_mentions(text)
    (ROOT / 'comment.md').write_text(text, encoding='utf-8')
    (ROOT / 'comment.quiet').unlink(missing_ok=True)
    if quiet:
        (ROOT / 'comment.quiet').write_text('', encoding='utf-8')
    try:
        print(text)
    except UnicodeEncodeError:
        # Windows consoles may start with a legacy code page (for example GBK).
        # Replies contain mathematical symbols that those encodings cannot print.
        # Switch the stream to UTF-8 when possible, while keeping redirected and
        # test streams that do not implement reconfigure() usable.
        out = sys.stdout
        reconfigure = getattr(out, 'reconfigure', None)
        if callable(reconfigure):
            try:
                reconfigure(encoding='utf-8', errors='strict')
                print(text)
                return
            except (UnicodeEncodeError, OSError, ValueError):
                pass
        encoding = getattr(out, 'encoding', None) or 'utf-8'
        safe = text.encode(encoding, errors='backslashreplace').decode(encoding)
        print(safe)


def now():
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')


def later_than(at, days):
    return (datetime.strptime(at, '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc) + timedelta(days=days)).strftime('%Y-%m-%dT%H:%M:%SZ')


def later(days):
    return (datetime.now(timezone.utc) + timedelta(days=days)).strftime('%Y-%m-%dT%H:%M:%SZ')


def ownership_form(f):
    return not f.get('all_skipped') and not f.get('second_of') and f.get('user') != 'desk-ai'


def paper_owner(lean, pid):
    """论文归第一个交了形式化（写出了命题）的参与者：之后只有他能再交形式化。全部跳过的、审计台 AI 的第二版不算。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and ownership_form(f)]
    return min(forms, key=lambda f: f.get('issue') or 0)['user'] if forms else None


COVER_DAYS = 0   # 未覆盖结论在审计台 AI 清点后立即开放给其他人接力（不再锁 7 天）


def coverage(f):
    """一份形式化覆盖了论文多少四类主结论（审计台 AI 审核时清点）：(比例, 缺的结论)。
    没清点过的算 0：不给全篇审计分，等审计台 AI 补清点（ai_desk.cover）。"""
    cov = f.get('coverage') or {}
    res = core_results(cov.get('results') or [])
    if not res:
        return 0.0, []
    missing = [m for m in cov.get('missing') or [] if is_core_result(m) and any(same(m, r) for r in res)]
    # 清点按 results 计数。同一结论缺多个子项时只扣一次，明细仍逐项返回。
    unique = set(res)
    gaps = sum(any(same(r, m) for m in missing) for r in unique)
    return (len(unique) - gaps) / len(unique), missing


def _form_covered(lean, f, ref, claims_by_form=None):
    """单份形式化 f 在论文主结论清单 ref 里覆盖了哪些条目（按 label 去重匹配）。
    - 已清点过（f['coverage']['results'] 非空）：以清点结果为准，但若该份在 lean['claims'] 里
      对某条 r 有对应命题、却全都没过审（disputed/pending）且没写进 skipped，则该条不算覆盖；
    - 尚未清点过：按该份里已过审（frozen/proved/refuted）的命题匹配（单个子项不替代整条）。"""
    if claims_by_form is None:
        fclaims = [c for c in (lean.get('claims') or {}).values() if c.get('form') == f.get('id') and c.get('status') != 'retired']
    else:
        fclaims = claims_by_form.get(f.get('id'), ())
    skips = [k.get('label') for k in (f.get('skipped') or []) if isinstance(k, dict) and k.get('label')]
    approved = [c.get('label') for c in fclaims if c.get('status') in ('frozen', 'proved', 'refuted') and c.get('label')]
    cov_res = core_results((f.get('coverage') or {}).get('results') or [])
    if cov_res:
        _, miss = coverage(f)
        got = [r for r in cov_res if not any(same(r, x) for x in miss)]
        out = set()
        for r in ref:
            if not any(same(r, x) for x in got):
                continue
            matched = [c for c in fclaims if c.get('label') and same(r, c['label'])]
            if matched and not any(c.get('status') in ('pending', 'frozen', 'proved', 'refuted') for c in matched) \
                    and not any(same(r, s) for s in skips):
                continue
            out.add(r)
        return out
    out = set()
    for r in ref:
        r_whole = all(p is None for _, p in atoms(r))
        for lb in approved:
            if not same(r, lb):
                continue
            if r_whole and any(p is not None for _, p in atoms(lb)):
                continue
            out.add(r)
            break
    return out


def user_cover(lean, pid, user):
    """同一 (user, paper) 所有有效形式化合并后的覆盖率（按 label 去重）：(代表形式化, 比例, 缺的结论)。
    旧版里已过审（frozen/proved/refuted）的命题保留生效，与后续增量补交合并计算。没有形式化返回 None。"""
    u = str(user or '').lower()
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and str(f.get('user', '')).lower() == u
             and not f.get('all_skipped') and not f.get('second_of')]
    if not forms:
        return None
    counted = [f for f in forms if core_results((f.get('coverage') or {}).get('results') or [])]
    if not counted:
        best = max(forms, key=lambda f: f.get('issue') or 0)
        return (best, 0.0, [])
    ref = list(dict.fromkeys(max((core_results(f['coverage']['results']) for f in counted), key=len)))
    claims_by_form = {}
    for c in (lean.get('claims') or {}).values():
        if c.get('paper') == pid and c.get('status') != 'retired':
            claims_by_form.setdefault(c.get('form'), []).append(c)
    covered = set()
    for f in forms:
        covered |= _form_covered(lean, f, ref, claims_by_form)
    missing = [r for r in ref if r not in covered]
    best = max(counted, key=lambda f: (coverage(f)[0], f.get('issue') or 0))
    return best, len(covered) / len(ref), missing


def owner_cover(lean, pid):
    """论文主人所有有效形式化合并后的覆盖率（按 label 去重）：(形式化, 比例, 缺的结论)。没有主人返回 None。"""
    who = paper_owner(lean, pid)
    if not who:
        return None
    return user_cover(lean, pid, who)


def open_missing(lean, pid, at=None):
    """论文已清点但还没被任何人覆盖的四类主结论：立即开放给其他人接力形式化。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of')
             and str(f.get('user', '')).lower() != 'desk-ai']
    counted = [f for f in forms if core_results((f.get('coverage') or {}).get('results') or [])]
    if not counted:
        return []
    ref = list(dict.fromkeys(max((core_results(f['coverage']['results']) for f in counted), key=len)))
    if not ref:
        return []
    claims_by_form = {}
    for c in (lean.get('claims') or {}).values():
        if c.get('paper') == pid and c.get('status') != 'retired':
            claims_by_form.setdefault(c.get('form'), []).append(c)
    covered = set()
    for f in forms:
        covered |= _form_covered(lean, f, ref, claims_by_form)
    return [r for r in ref if r not in covered]


def open_claims(lean, pid=None):
    """已冻结但还没证明或证伪的命题（向所有人开放接力 prove / refute）。"""
    return [c for c in (lean.get('claims') or {}).values()
            if (pid is None or c.get('paper') == pid) and c.get('status') == 'frozen'
            and not c.get('result') and str(c.get('user') or '').lower() != 'desk-ai']


def published(c, claims):
    """这条 Lean 确认的问题能不能公示（进问题页）：维护者 /checked 过；或者通过了自动关卡（AI 定性、核对版本、重算反例），
    并且没有未处理的 misformal（开了就撤下，等审计台 AI 复核）。过了关卡就公示，没有公示期。"""
    if not lean_confirmed(c, claims) or any(r.get('status') == 'open' for r in c.get('reports', [])):
        return False
    if c.get('checked'):
        return True
    j = c.get('judge') or {}
    return bool(j.get('passed'))


def issue():
    return dict(number=int(os.environ.get('ISSUE_NUMBER', '0')), title=os.environ.get('ISSUE_TITLE', ''),
                body=os.environ.get('ISSUE_BODY', ''), user=os.environ.get('ISSUE_USER', ''))


def norm(label):
    return _norm_text(str(label or ''))


@lru_cache(maxsize=16384)
def _norm_text(text):
    return re.sub(r'\s+', ' ', text).strip().lower()


ROMAN = {'i': 1, 'v': 5, 'x': 10, 'l': 50, 'c': 100, 'd': 500, 'm': 1000}


def _sub_item(tok):
    """子项编号归一：数字 ('n', 3)；罗马数字 ('r', 3)；单个字母 ('a', 3)。单字母 i、v、x 按罗马数字算。"""
    tok = tok.strip()
    if tok.isdigit():
        return ('n', int(tok))
    if re.fullmatch(r'[ivxlcdm]+', tok) and (len(tok) > 1 or tok in 'ivx'):
        vals = [ROMAN[ch] for ch in tok]
        return ('r', sum(-v if i + 1 < len(vals) and v < vals[i + 1] else v for i, v in enumerate(vals)))
    if re.fullmatch(r'[a-z]', tok):
        return ('a', ord(tok) - 96)
    return None


def _sub_range(a, b):
    if not a or not b or a[0] != b[0] or not 0 < b[1] - a[1] <= 50:
        return {x for x in (a, b) if x}
    return {(a[0], v) for v in range(a[1], b[1] + 1)}


def _subitems(rest):
    """编号后面紧跟的全部子项：(i)、(i),(ii)、(i)-(iii)、(i, ii)、(i-iii) 都收进来。返回 (子项集合或 None, 用掉的字符数)。"""
    items, pos, dash = set(), 0, False
    while True:
        m = re.match(r'\s*[(（]\s*([0-9a-z]+(?:\s*(?:,|，|-|–|—|and|or|to)\s*[0-9a-z]+)*)\s*[)）]', rest[pos:])
        if not m:
            break
        toks = re.split(r'\s*(,|，|-|–|—|and|or|to)\s*', m[1])
        vals, seps = [_sub_item(t) for t in toks[::2]], toks[1::2]
        if None in vals:
            break
        first = vals[0]
        if dash and items and last:
            items |= _sub_range(last, first)
        items.add(first)
        for sep, prev, nxt in zip(seps, vals, vals[1:]):
            items |= _sub_range(prev, nxt) if sep in '-–—to' else {nxt}
        last, pos = vals[-1], pos + m.end()
        sep = re.match(r'\s*(,|，|&|-|–|—|and|or|to)\s*(?=[(（])', rest[pos:])
        if not sep:
            break
        dash = sep[1] in '-–—to'
        pos += sep.end()
    return (frozenset(items) or None), pos


def _sub_match(p, q):
    """双方都指明子项时须有交集；子项写法风格不同（数字对字母）时只按编号比。"""
    if not p or not q:
        return True
    if not {s for s, _ in p} & {s for s, _ in q}:
        return True
    return bool(p & q)


@lru_cache(maxsize=65536)
def atoms(label):
    """标签里的「Theorem 5.2」「Lemma 4」这类编号，用来匹配两个人写法不同的同一条结论。"""
    label = str(label or '').lower()
    out, kind, end = set(), None, None
    for match in re.finditer(r'[a-zéè]+|\d+(?:\.\d+)*', label):
        tok = match.group()
        if end is not None and match.start() < end:   # 已被子项 (a)、(ii) 用掉
            continue
        if tok.isalpha():
            if tok not in ('and', 'or'):
                kind, end = KINDS.get(tok) or KINDS.get(tok.rstrip('s')), None
        elif kind:
            # 已取到编号后只接收并列编号，不能把 Theorem 2(1) 的子项 1 当成 Theorem 1。
            if end is not None and not re.fullmatch(r'\s*(?:[,，&/–—-]|,?\s*(?:and|or))\s*', label[end:match.start()]):
                kind = None
                continue
            part, used = _subitems(label[match.end():])
            out.add(((kind, tok), frozenset(part) if part is not None else None))
            end = match.end() + used
    return frozenset(out)


@lru_cache(maxsize=65536)
def same(a, b):
    if norm(a) == norm(b):
        return True
    # 整条与子项可以对应，双方都指明子项时须一致。
    left, right = atoms(a), atoms(b)
    return any(x == y and _sub_match(p, q) for x, p in left for y, q in right)


# 标签里有这些词的，写的是证明里的一步、特例或引用，不是那条主结论本身
PARTIAL = re.compile(r'\b(?:proofs?|steps?|cases?|consequences?|part of|towards?)\b', re.I)


# 旁注：不以结论打头时，没做完也不挡它提到的那条主结论
ASIDE = re.compile(r'\b(?:proofs?|steps?|remarks?|examples?|tables?|figures?|after|used|using)\b', re.I)
PAGE = re.compile(r'^\W*(?:pdf\s+)?pp?\.\s*\d+(?:\s*[-–—]\s*\d+)?\s*[,，:：;·]\s*', re.I)


def _head(label):
    """标签打头的那条主结论：(类型, 编号, 子项)。认 Theorem 2.1、Lemma B.0.2、Theorem A；没有编号的返回 None。"""
    return _head_text(str(label or ''))


@lru_cache(maxsize=16384)
def _head_text(text):
    label = PAGE.sub('', text)   # 「PDF p. 8, Theorem 4.1」先去掉页码
    m = re.match(r"\W*(?:main\s+)?([a-zéè]+)\.?\s*([ivxl]+(?:\.\d+)+|(?:[a-z]\.?)?\d+(?:[.-]\d+)*|[a-z](?![a-z]))(['’*]*)", str(label or '').lower())
    if not m or KINDS.get(m[1]) not in CORE_KINDS:
        return None
    return KINDS[m[1]], m[2] + m[3].replace('’', "'"), _subitems(str(label).lower()[m.end():])[0]


def states_result(result, label):
    """命题（标签 label）写的是不是清点出的这条主结论本身，计「审完一篇」用。比 same() 严：只看标签打头的那个编号，
    「Theorem 1 proof, step 2」「Lemma 7, used in Theorem 1」都不算证完 Theorem 1；一条命题最多对上一个编号。"""
    if norm(result) == norm(label):
        return is_core_result(label)
    a, b = _head(result), _head(label)
    return bool(a and b and a[:2] == b[:2] and _sub_match(a[2], b[2]) and not PARTIAL.search(str(label)))


NUM = r"(?:[ivxl]+(?:\.\d+)+|(?:[a-z]\.?)?\d+(?:\.\d+)*|[a-z](?![a-z]))['’*]*"
ITEM = re.compile(rf'\s*(?:(?:main\s+)?([a-zéè]+)\.?\s*)?(?<![a-z])({NUM})')
RANGE_END = re.compile(rf'\s*(?:[-–—~～]|to\b)\s*(?:[a-zéè]+\.?\s*)?({NUM})')
PLURAL = {'theorems': 'theorem', 'thms': 'theorem', 'lemmas': 'lemma', 'lemmata': 'lemma', 'propositions': 'proposition',
          'props': 'proposition', 'corollaries': 'corollary', 'cors': 'corollary'}


def _between(lo, hi):
    """编号范围 1–10、2.1–2.4 里的全部编号；看不懂的只认两头。"""
    a, b = lo.rpartition('.'), hi.rpartition('.')
    if a[0] == b[0] and a[2].isdigit() and b[2].isdigit() and 0 < int(b[2]) - int(a[2]) <= 200:
        return {a[0] + a[1] + str(n) for n in range(int(a[2]), int(b[2]) + 1)}
    return {lo, hi, f'{lo}-{hi}'}   # 「Theorem 4-1」也可能是一个编号


def _listed(label):
    """标签里并列点名的全部主结论：[(类型, 编号, 子项)]。认「Theorem 1, Theorem 2 and 3」「Theorems 1–10」；
    「Corollary 5 of Theorem 1」「as in Theorem 24」这类引用不算点名。"""
    text = re.sub(r'^\W+', '', PAGE.sub('', str(label or '')).lower())
    starts, depth = [0], 0
    for m in re.finditer(r'[(（]|[)）]|[,，;；/&、]|\b(?:and|or)\b', text):
        if m[0] in '(（':
            depth += 1
        elif m[0] in ')）':
            depth = max(0, depth - 1)
        elif not depth:
            starts.append(m.end())
    out, kind, whole = [], None, False   # whole：前一项只写了编号，后面的光编号才接着算（「Theorem 1, n = 2, 3」的 3 不算）
    for start, end in zip(starts, starts[1:] + [len(text)]):
        part = text[start:end]
        m = ITEM.match(part)
        word = m and m[1]
        if word:
            kind = PLURAL.get(word) or (KINDS.get(word) if KINDS.get(word) in CORE_KINDS else None)
        if not m or not kind or not (word or whole):
            whole = whole and not re.sub(r'\W|\b(?:and|or)\b', '', part)   # 「, and」中间的空段不打断
            continue
        num, rest = m[2].replace('’', "'"), part[m.end():]
        sub, used = _subitems(rest)
        stop = RANGE_END.match(rest)
        out += [(kind, n, sub) for n in (_between(num, stop[1]) if stop else {num})]
        tail = rest[stop.end() if stop else used:]
        whole = not re.sub(r'\W|\b(?:and|or)\b', '', tail)
    return out


def leaves_open(result, label):
    """没证完的命题或 skipped 里的一条（标签 label），是不是这条主结论的全部或一部分：是的话这条主结论不算证完。
    和 states_result 相反，这里宁可多算：「Theorem 1, general case」「Remaining cases of Theorem 1」「Theorems 1–10」都算。
    只有纯证明步骤，和不以结论打头的旁注（Remark after Theorem 1）不算。"""
    if norm(result) == norm(label):
        return True
    if re.search(r'\b(?:proofs?|steps?)\b', str(label or ''), re.I):
        return False
    a, named = _head(result), _listed(label)
    if a and named:
        return any(a[:2] == x[:2] and _sub_match(a[2], x[2]) for x in named)
    return not ASIDE.search(str(label or '')) and same(result, label)


def milder(a, b):
    """两个严重程度里较轻的一档；不认识的写法当作笔误。"""
    ra = MILD_FIRST.index(a) if a in MILD_FIRST else 0
    rb = MILD_FIRST.index(b) if b in MILD_FIRST else 0
    return MILD_FIRST[min(ra, rb)]


def fails(s):
    return [c for c in s.get('claims', []) if c.get('status') == 'fail']


def bounty(citations):
    """按引用数给的赏金倍数；没有引用数当 0。"""
    return next((m for least, m in BOUNTY if (citations or 0) >= least), 1)


def fame(citations, landmark=False):
    """知名度倍数：√引用数 ÷ 3，最低 1、最高 FAME_MAX（50），保留一位小数；里程碑论文保底 LANDMARK_FAME（20，高引按实际更高算）。
    100 次引用约 ×3.3，1000 次约 ×10.5，3600 次 ×20，22500 次封顶 ×50。没有引用数当 0。"""
    try:
        c = max(0.0, float(citations or 0))
    except (TypeError, ValueError):
        c = 0.0
    base = min(float(FAME_MAX), max(1.0, round(c ** 0.5 / 3, 1)))
    return max(float(LANDMARK_FAME), base) if landmark else base


def landmark(task):
    """待领池里标为里程碑的论文（spotlight 以「里程碑」开头）。"""
    return str((task or {}).get('spotlight') or '').startswith('里程碑')


def score(s, mult=1):
    """一篇提交的分值：退回 0 分；有确认问题按最高档乘赏金倍数；其余（通过、等交叉复核）1 分。"""
    if s['status'] == 'rejected' or not s.get('rerun_ok'):
        return 0
    vals = [c['severity'] for c in s.get('confirmed') or [] if isinstance(c, dict) and c.get('severity') in POINTS]
    return max((POINTS[v] * mult for v in vals), default=PENDING_POINTS)


def refresh():
    """按规则从 submissions.json 重算每篇提交的状态、确认问题和分数，同步 claims.json 和贡献榜。
    结果只取决于提交本身，所以随时重算都一样。维护者的裁决（override）优先。"""
    subs = load('submissions.json', [])
    claims = load('claims.json', {})
    tasks = load('tasks.json', [])
    mult = {t['id']: bounty(t.get('citations')) for t in tasks}
    by_paper = {}
    for s in subs:
        by_paper.setdefault(s['paper'], []).append(s)
    for pid, group in by_paper.items():
        valid = [s for s in group if s.get('rerun_ok') and s.get('override') != 'reject']
        open_labels = []
        for s in group:
            if s.get('override') == 'reject' or not s.get('rerun_ok'):
                s.update(status='rejected', confirmed=[], points=0)
                continue
            if isinstance(s.get('override'), list):
                sev = {c['label']: c.get('severity') for c in fails(s)}
                s['confirmed'] = [dict(label=l, severity=sev.get(l) if sev.get(l) in POINTS else '笔误') for l in s['override']]
                continue
            s.pop('unconfirmed', None)
            confirmed, waiting = [], []
            for c in fails(s):
                peers = [d for o in valid if o['user'] != s['user'] for d in fails(o) if same(c['label'], d['label'])]
                if peers:
                    sev = c.get('severity')
                    for d in peers:
                        sev = milder(sev, d.get('severity'))
                    confirmed.append(dict(label=c['label'], severity=sev))
                else:
                    waiting.append(c['label'])
            s['confirmed'] = confirmed
            s['waiting'] = waiting
            open_labels += [l for l in waiting if not any(same(l, x) for x in open_labels)]
        auditors = {s['user'] for s in valid}
        still_open = CROSS_CHECK_OPEN and bool(open_labels) and len(auditors) < MAX_AUDITORS
        for s in valid:
            if isinstance(s.get('override'), list):
                s['status'] = 'accepted'
            else:
                s['status'] = 'needs_check' if still_open and s.get('waiting') else 'accepted'
                if not still_open:
                    s['unconfirmed'] = s.pop('waiting', [])
            s['points'] = score(s, mult.get(pid, 1))
        c = claims.get(pid)
        if c and c['status'] == 'claimed':
            continue  # 有人正在做，等他提交或过期
        if not valid:
            claims.pop(pid, None)
        elif still_open:
            claims[pid] = dict(status='check', check=open_labels, auditors=sorted(auditors),
                               user=valid[-1]['user'], at=valid[-1]['at'])
        else:
            claims[pid] = dict(status='done', auditors=sorted(auditors), user=valid[-1]['user'], at=valid[-1]['at'])
    queue = lean_queue(subs)
    mark_leads(claims, queue)
    save('submissions.json', subs)
    save('claims.json', claims)
    save('leaderboard.json', board(subs, tasks))
    save('lean_queue.json', queue)
    return subs, claims


def mark_leads(claims, queue):
    """Python 时期审完（done）、但还有历史线索没人形式化（Lean 状态 queued）的论文，在 claims 里记上 leads，
    重新开放领取并排在最前（实质性优先）。线索被形式化后 leads 自动去掉。"""
    open_ = {}
    for x in queue:
        if (x.get('lean') or {}).get('status') == 'queued':
            open_.setdefault(x['paper'], []).append(dict(label=x['label'], severity=x['severity']))
    for pid, c in claims.items():
        if c.get('status') == 'done' and open_.get(pid):
            c['leads'] = open_[pid]
        else:
            c.pop('leads', None)
    return claims


def lead_rank(c):
    """领取排序用：0 有实质性线索 · 1 有其他线索 · 2 没有。"""
    leads = (c or {}).get('leads') or []
    return 0 if any(x.get('severity') == '实质性' for x in leads) else 1 if leads else 2


VALID_PARTNER_STATUSES = frozenset({'second', 'frozen', 'proved', 'refuted'})


def published_at(c):
    """公示时间：维护者 /checked 的时间，或通过自动关卡的真实时间（旧数据残留的未来 publish_at 截回 judge.at）。"""
    checked_at = (c.get('checked') or {}).get('at')
    if checked_at:
        return checked_at
    j = c.get('judge') or {}
    ja, jp = j.get('at') or '', j.get('publish_at') or ''
    if ja and jp:
        return min(ja, jp)
    return ja or jp


def equivalent(c, claims):
    """另一人独立写的形式化与这条被证明等价（对方那条须已过审或为独立第二版，不能是 retired / disputed / pending）。"""
    for e in c.get('equiv', []):
        d = claims.get(e['other'])
        if d and d.get('status') in VALID_PARTNER_STATUSES and d['user'].lower() != c['user'].lower():
            return True
    return False


PCC_OK_ACTIONS = ('CLEAN_EXACT', 'VALID_WITH_ANNOTATED_REPAIR')


def pcc_passed(c):
    """命题已通过 PCC v5.1 语义忠实度直审放行（核对 Lean 语义忠实即可放行，无需盲写第二版）。"""
    return any(
        r.get('verdict') == 'ok'
        and str(r.get('pcc_version') or '') == '5.1'
        and str(r.get('pcc_action') or '') in PCC_OK_ACTIONS
        for r in c.get('reviews') or ()
    )


def lean_confirmed(c, claims):
    """命题已冻结并被 Lean 证伪，且经独立等价或 PCC v5.1 语义忠实度复核通过。claims 是 lean.json 的 claims。"""
    return c.get('status') == 'refuted' and (equivalent(c, claims) or pcc_passed(c))


def equiv_module(e):
    """一条等价记录的证明模块。参与者用 equiv 交的，以前没记 module：证明就在 Sub.S<issue 号>。"""
    return e.get('module') or (f'Sub.S{e["issue"]}' if e.get('issue') else None)


@lru_cache(maxsize=1)
def _legacy_equiv_times():
    """早期没记 at 的等价证明，按 lean/Sub 中对应文件首次入库的 UTC 时间补齐。
    用 git log --diff-filter=A --format='%h %ct' --name-only -- lean/Sub 核对。CI 浅克隆没有这些历史。
    审计台 AI 共用原提交的 issue，不能拿它的创建时间当作复核时间。
    """
    rows = json.loads(Path(__file__).with_name('legacy_equiv_times.json').read_text(encoding='utf-8'))
    return {module: row['at'] for row in rows for module in row['modules']}


def problem_confirmed_at(c, claims, *, require_both=False):
    """找到问题的基础分和补分都记在反例与独立复核首次齐备时。旧记录实在缺时间就保留反例日期。"""
    result = (c.get('result') or {}).get('at') or ''
    # 老记录有用空格分隔日期和时间的 UTC 时间戳，比较前统一成 ISO 格式。
    result = result.replace(' ', 'T')
    times = []
    for e in c.get('equiv') or []:
        if not equivalent(dict(c, equiv=[e]), claims):
            continue
        at = e.get('at') or _legacy_equiv_times().get(equiv_module(e))
        if at:
            times.append(at.replace(' ', 'T'))
    for r in c.get('reviews') or []:
        if (r.get('verdict') == 'ok'
                and str(r.get('pcc_version') or '') == '5.1'
                and str(r.get('pcc_action') or '') in PCC_OK_ACTIONS
                and r.get('at')):
            times.append(str(r['at']).replace(' ', 'T'))
    if require_both and (not result or not times):
        return ''
    return max(result, min(times, default=''))


def claim_view(c, claims):
    """一条命题的判定结果，保存 lean.json 时写进 claim['view']（见 lean_desk.save_state），前端、desk.py 和冒烟测试只读它：
    equiv 是 equivalent（另一人独立写的版本和它证出了等价，证明成立的命题计分也看它）；confirmed 是 lean_confirmed（证伪 + equiv）；
    public 是 published（过了自动关卡、没有开着的异议，已公示）；
    step 是「Lean 确认」走到哪一步的代码：'' 还不是 Lean 确认；done 已公示；其余是确认了但没公示的原因——
    gate_review 公示前 AI 复核写法、reported 有异议已撤下、corrected 论文新版本已改正、gate_failed 自动关卡没通过、gate_wait 等自动关卡。
    列表索引 lean_index.json 里的代码（tools/web_data.py）也取这里的 step。规则只在这里和上面几个函数里；
    代码显示成什么文字由前端定（web/src/lib/lean.ts leanStatusTag）。"""
    conf, pub = lean_confirmed(c, claims), published(c, claims)
    if pub:
        step = 'done'
    elif not conf:
        step = ''
    else:
        opened = [r for r in c.get('reports') or [] if r.get('status') == 'open']
        j = c.get('judge') or {}
        if opened:
            step = 'gate_review' if all(r.get('auto') for r in opened) else 'reported'
        elif (j.get('version') or {}).get('corrected_in'):
            step = 'corrected'
        else:
            step = 'gate_failed' if j else 'gate_wait'
    return dict(equiv=equivalent(c, claims) or pcc_passed(c), confirmed=conf, public=pub, step=step)


def lean_status(lead, claims):
    """一条线索的 Lean 状态，由本仓库 Lean 流程的 data/lean.json 推出（同一论文、标签匹配的命题）：
    queued 还没人形式化 · in_progress 已形式化，未出结论 · lean_confirmed 证伪、独立第二版等价且维护者 /checked ·
    claim_holds 被 Lean 证明成立 · formalisations_disagree 有的版本被证明、有的被证伪。"""
    mine = [c for c in claims.values() if c.get('paper') == lead['paper'] and c.get('status') != 'retired'
            and any(same(a, c.get('label')) for a in lead['aliases'] or [lead['label']])]
    if not mine:
        return dict(status='queued')
    names = sorted(c['id'] for c in mine)
    proved = any(c['status'] == 'proved' for c in mine)
    refuted = any(c['status'] == 'refuted' for c in mine)
    done = [c for c in mine if published(c, claims)]
    if proved and refuted:
        return dict(status='formalisations_disagree', names=names)
    if done:
        c = done[0]
        j = c.get('judge') or {}
        return dict(status='lean_confirmed', names=names, detail=j.get('fact') or c.get('plain') or c.get('original', ''),
                    checks=dict(lean=True, python=bool((j.get('recompute') or {}).get('ok')), version=True, human=False, author=False),
                    at=published_at(c) or None)
    return dict(status='claim_holds' if proved else 'in_progress', names=names)


def lean_queue(subs, lean=None):
    """Lean 核实队列：每条交叉一致（两人都判 fail）的结论一项，按 (论文, 结论) 合并。
    状态由本仓库的 Lean 流程（data/lean.json）推出，见 lean_status 和 AUDIT_STANDARD.md。"""
    claims = (lean if lean is not None else load('lean.json', {})).get('claims', {})
    leads = []
    for s in subs:
        if s['status'] == 'rejected':
            continue
        for c in s.get('confirmed') or []:
            lead = next((x for x in leads if x['paper'] == s['paper'] and same(x['label'], c['label'])), None)
            if not lead:
                lead = dict(id=f"{s['paper']}#{c['label']}", paper=s['paper'], label=c['label'], severity=c['severity'],
                            users=[], issues=[], aliases=[])
                leads.append(lead)
            if c['label'] not in lead['aliases']:
                lead['aliases'].append(c['label'])
            lead['severity'] = milder(lead['severity'], c['severity'])
            if s['user'] not in lead['users']:
                lead['users'].append(s['user'])
                lead['issues'].append(s['issue'])
    for lead in leads:
        lead['lean'] = lean_status(lead, claims)
    order = {'实质性': 0, '轻微': 1, '笔误': 2}
    return sorted(leads, key=lambda x: (order.get(x['severity'], 3), x['paper'], x['label']))


def board(subs, tasks=(), credits=None):
    """贡献榜。总分只算 Lean 分（data/lean_credits.json）。
    Python 时期（2026-12-10 停收）的线索分照旧算出来放在 clue_points，只作荣誉记录，权重 0；那段工作的回报是「审计先驱者」徽章。
    Lean 流程上线前用内部流水线（AI4math）记的分（source=AI4math）也一样：明细保留，放在 early_points，只作「早期贡献」记录，
    不进总分。一视同仁：那些论文想拿分，要按现在的流程重新走一遍。"""
    credits = load('lean_credits.json', []) if credits is None else credits
    agg = {}
    new = lambda u: agg.setdefault(u, dict(user=u, points=0, clue_points=0, lean_points=0, early_points=0, reviewed=0, pending=0,
                                           recommended=0, lean={}, sev={k: 0 for k in (*POINTS, '无确认')}))
    for c in credits:
        if not isinstance(c, dict) or c.get('kind') not in LEAN_KINDS or not c.get('user'):
            continue
        b = new(c['user'])
        pts = c.get('points', 0)
        if c.get('source') == 'AI4math':   # 早期内部流水线的分：只作荣誉记录，不进总分
            b['early_points'] += pts
            continue
        b['points'] = round(b['points'] + pts, 2)
        b['lean_points'] = b['points']
        b['lean'][c['kind']] = b['lean'].get(c['kind'], 0) + int(c.get('count', 1))
    for s in subs:
        if s['status'] not in ('accepted', 'needs_check') or not s.get('points'):
            continue
        b = new(s['user'])
        b['clue_points'] += s['points']   # Python 时期的分：只作荣誉记录，权重 0，不进总分
        if s['status'] == 'accepted':
            b['reviewed'] += 1
            vals = [c['severity'] for c in s.get('confirmed') or [] if c.get('severity') in POINTS]
            b['sev'][max(vals, key=POINTS.get) if vals else '无确认'] += 1
        else:
            b['pending'] += 1
    hit = {s['paper'] for s in subs if s['status'] != 'rejected'
           and any(c.get('severity') == '实质性' for c in s.get('confirmed') or [])}
    for t in tasks:
        if t.get('added_by') and t['id'] in hit:
            b = new(t['added_by'])
            b['clue_points'] += OLD_RECOMMEND_POINTS   # 旧规则，权重 0
            b['recommended'] += 1
    return sorted(agg.values(), key=lambda b: (-b['points'], b['user']))


# arXiv 编号：2007 年 4 月以后是 1807.06376；以前是 math/0207208（可能带子类，如 math.CO/0207208，子类不算编号的一部分）
ARXIV_ID = r'(?:\d{4}\.\d{4,5}|[a-z][a-z-]*(?:\.[A-Z]{2})?/\d{7})'
# 没有 arXiv 编号的论文用 DOI（docs/DOI_PAPERS.md）：编号写成 doi: 加小写 DOI，如 doi:10.3390/photonics13010070
DOI_ID = r"10\.\d{4,9}/[^\s\"'<>`\\]+"   # 不收引号、反斜杠：编号要能安全放进命令
# 标题里的论文编号（claim / formalise 等）：arXiv 编号，或 DOI（可带 doi: 前缀或 https://doi.org/）
PAPER_REF = rf'(?:(?:https?://(?:dx\.)?doi\.org/|doi:\s*)?{DOI_ID}|{ARXIV_ID})'


def _doi(ref):
    """DOI 的各种写法 → doi:<小写 DOI>；arXiv 自己的 DOI（10.48550/arXiv.…）→ arXiv 编号；不是 DOI 返回 None。"""
    m = re.fullmatch(rf'(?:https?://(?:dx\.)?doi\.org/|doi:\s*)?({DOI_ID})', str(ref).strip(), re.I)
    if not m:
        return None
    d = m.group(1).lower().rstrip('.,;/')
    while d.endswith(')') and d.count('(') < d.count(')'):   # 句子里的「（见 10.x/y）」：去掉不成对的右括号
        d = d[:-1].rstrip('.,;')
    a = re.fullmatch(r'10\.48550/arxiv\.(.+)', d)
    if a:
        return norm_id(a.group(1))
    return 'doi:' + d


def sh(pid):
    """论文编号放进给 Agent 的命令里：DOI 可能带括号、分号（10.1016/0022-247x(65)90049-1），要加引号。arXiv 编号原样。"""
    return shlex.quote(str(pid))


def is_doi(pid):
    return str(pid or '').startswith('doi:')


def norm_id(pid):
    """arXiv：去掉版本号和旧编号里的子类，math.CO/0207208v2 → math/0207208。DOI：doi:<小写 DOI>。"""
    d = _doi(pid)
    if d:
        return d
    pid = re.sub(r'v\d+$', '', str(pid).strip().lower())
    return re.sub(r'^([a-z-]+)\.[a-z]{2}/', r'\1/', pid)


def paper_id(text):
    """标题里的论文编号。先找 DOI（DOI 里的数字段可能像 arXiv 编号），再找 arXiv 编号。"""
    m = re.search(rf'(?:https?://(?:dx\.)?doi\.org/|doi:\s*|\b)({DOI_ID})', text, re.I)
    if m:
        return norm_id(m.group(1))
    # 版本号和编号之间没有单词边界；.pdf、查询参数和片段前则有。
    m = re.search(rf'\b({ARXIV_ID})(?:v\d+)?\b', text, re.I)
    return norm_id(m.group(1)) if m else None


def paper_url(pid, version=''):
    """原文链接：arXiv 论文链到 abs 页（给了 vN 就链那一版），DOI 论文链到 doi.org。"""
    if is_doi(pid):
        return 'https://doi.org/' + pid[4:]
    v = version if re.fullmatch(r'v\d+', str(version or '')) else ''
    return f'https://arxiv.org/abs/{pid}{v}'


def deepmind_path(pid):
    """DeepMind formal-papers 里的位置：(仓库年份后缀, arxiv/ 下的目录名)。
    旧编号按年份分仓库（90 年代合在 1990s），目录名把斜杠换成短横线：math/0612500 → formal-papers-2006/arxiv/math-0612500。"""
    m = re.fullmatch(r'([a-z-]+)/(\d\d)(\d{5})', pid)
    if m:
        return ('1990s' if m.group(2) >= '90' else '20' + m.group(2)), f'{m.group(1)}-{m.group(2)}{m.group(3)}'
    return '20' + pid[:2], pid


ARXIV_API = 'https://export.arxiv.org/api/query?id_list='
PUBLISHED = 'published'   # DOI 论文的「版本」：出版版
DEEPMIND = 'https://api.github.com/repos/google-deepmind/formal-papers-{repo}/contents/arxiv/{path}'
UA = {'User-Agent': 'paper-audit-desk-bot/1.0'}


def _get(url, headers=None, timeout=30):
    """GET，返回 (状态码, 文本)；网络出错返回 (0, 错误)。"""
    import urllib.error, urllib.request
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={**UA, **(headers or {})}), timeout=timeout) as r:
            return r.status, r.read().decode()
    except urllib.error.HTTPError as e:
        return e.code, ''
    except Exception as e:  # noqa: BLE001
        return 0, str(e)


def latest_version(pid):
    """arXiv 上的最新版本号（如 v3）；查不到返回 None。DESK_NO_ARXIV=1 时不查（测试用）。
    DOI 论文没有 vN，以出版版为准，返回 PUBLISHED。"""
    if is_doi(pid):
        return PUBLISHED
    if os.environ.get('DESK_NO_ARXIV'):
        return None
    code, text = _get(ARXIV_API + pid)
    m = re.search(r'<id>\s*https?://arxiv\.org/abs/' + re.escape(pid) + r'(v\d+)\s*</id>', text or '') if code == 200 else None
    if m:
        return m.group(1)
    # API 限流或返回空结果时，只认这篇摘要页自身的版本链接，避免误读引用。
    url = paper_url(pid)
    code, page = _get(url, timeout=10)
    if code != 200:
        return None
    m = re.search(r'<meta\s+property="og:url"\s+content="' + re.escape(url) + r'(v\d+)"', page)
    return m.group(1) if m else None


def paper_version(pid, user, given=None):
    """这篇论文照哪一版形式化，由论文池定：领取时记下的最新版；没有领取记录就现查 arXiv；都查不到才用提交里写的。"""
    lease = load('claims.json', {}).get(pid) or {}
    if lease.get('version') and str(lease.get('user', '')).lower() == str(user).lower():
        return lease['version']
    return latest_version(pid) or given


class ArxivBusy(RuntimeError):
    """可重试的接口故障，不能据此认定论文不存在。"""


def arxiv_batch(ids):
    """一次取一批题录。只按返回的论文编号匹配，不能依赖顺序或条数。"""
    import xml.etree.ElementTree as ET
    code, text = _get(ARXIV_API + ','.join(ids) + f'&max_results={len(ids)}')
    if code != 200:
        error = ArxivBusy if code in (0, 408, 429) or code >= 500 else RuntimeError
        raise error(f'arXiv 暂时连不上（{code}）')
    try:
        root = ET.fromstring(text)
    except ET.ParseError as exc:
        raise ArxivBusy('arXiv 题录不完整') from exc
    if root.tag not in ('feed', '{http://www.w3.org/2005/Atom}feed'):
        raise ArxivBusy('arXiv 没有返回题录')
    found = {}
    for entry in root.findall('{*}entry'):
        def field(key):
            return ' '.join(entry.findtext('{*}' + key, '').split())

        link = re.fullmatch(r'https?://arxiv\.org/abs/(' + ARXIV_ID + r')(?:v[1-9]\d*)?', field('id'))
        if not link or (pid := norm_id(link[1])) not in ids:
            continue
        title, abstract, published = field('title'), field('summary'), field('published')
        category = entry.find('{*}primary_category')
        cat = category.get('term') if category is not None else None
        if not (title and abstract and cat and re.match(r'\d{4}-', published)):
            continue
        doi = field('doi')
        found[pid] = dict(title=title, field=cat, year=int(published[:4]), abstract=abstract,
                          doi=norm_id(doi) if _doi(doi) else None)
    if not found and (root.findall('{*}entry') or root.findtext('{*}totalResults', '').strip() != '0'):
        raise ArxivBusy('arXiv 返回的题录无法匹配')
    return found


def arxiv_meta(pid):
    """只在有效的空查询结果下返回 None。"""
    return arxiv_batch([pid]).get(pid)


OPENALEX_WORK = ('https://api.openalex.org/works/doi:{doi}?select=doi,title,publication_year,type,primary_topic,'
                 'abstract_inverted_index,primary_location,best_oa_location,locations')
S2_DOI = 'https://api.semanticscholar.org/graph/v1/paper/DOI:{doi}?fields=externalIds,isOpenAccess,openAccessPdf'
PDF_MAX = 60_000_000


def _get_bytes(url, limit=PDF_MAX, timeout=60):
    import doi_pdf
    return doi_pdf.download(url, UA, limit, timeout)


def openalex_meta(pid, get=None):
    """DOI 论文在 OpenAlex 上的标题、年份、领域、摘要、arXiv 编号（有 arXiv 版本时）和开放获取 PDF 的候选地址。
    查不到返回 None；OpenAlex 连不上抛 RuntimeError。"""
    import urllib.parse
    get = get or _get
    code, text = get(OPENALEX_WORK.format(doi=urllib.parse.quote(pid[4:], safe='/')))
    if code == 404:
        return None
    if code != 200:
        raise RuntimeError(f'OpenAlex 暂时连不上（{code}）')
    try:
        w = json.loads(text)
    except ValueError:
        raise RuntimeError('OpenAlex 返回的不是 JSON') from None
    title = re.sub(r'\s+', ' ', str(w.get('title') or '')).strip()
    if not title:
        return None
    inv = w.get('abstract_inverted_index') or {}
    words = sorted((i, word) for word, idx in inv.items() for i in idx)
    locs = [x for x in [w.get('best_oa_location')] + list(w.get('locations') or []) if x]
    arxiv = next((a for x in locs for a in [paper_id(str(x.get('landing_page_url') or '') + ' ' + str(x.get('pdf_url') or ''))]
                  if a and 'arxiv.org' in str(x.get('landing_page_url') or '') + str(x.get('pdf_url') or '') and not is_doi(a)), None)
    pdfs = list(dict.fromkeys(str(x['pdf_url']) for x in locs if x.get('pdf_url') and x.get('is_oa', True)))
    s2_unavailable = False
    if not arxiv:   # OpenAlex 常把预印本存成另一条：用 Semantic Scholar 的 externalIds 兜底
        c2, t2 = get(S2_DOI.format(doi=urllib.parse.quote(pid[4:], safe='/')))
        s2_unavailable = c2 not in (200, 404)
        try:
            record = json.loads(t2) if c2 == 200 else {}
            ids = record.get('externalIds') or {}
            a2 = ids.get('ArXiv')
            # 只采用同一 DOI 的开放出版版，排除预印本和作者接收稿。
            oa = record.get('openAccessPdf') or {}
            url = oa.get('url')
            if (record.get('isOpenAccess') is True and oa.get('status') in ('GOLD', 'HYBRID', 'BRONZE', 'DIAMOND')
                    and _doi(ids.get('DOI')) == pid and isinstance(url, str) and url):
                # 两个目录常给同一条失效的出版方链接。只为双方确认的开放出版版试 S2 公开副本。
                paper = record.get('paperId')
                published = any(x.get('pdf_url') == url and x.get('version') == 'publishedVersion'
                                and x.get('is_oa') is True for x in locs)
                if url not in pdfs:
                    pdfs.insert(1, url)
                if (published and _doi(w.get('doi')) == pid and not a2
                        and oa.get('status') in ('GOLD', 'HYBRID', 'DIAMOND')
                        and oa.get('license') in ('CC0', 'CCBY', 'CCBYSA', 'CCBYND', 'CCBYNC', 'CCBYNCSA', 'CCBYNCND')
                        and isinstance(paper, str) and re.fullmatch(r'[0-9a-f]{40}', paper)):
                    copy_url = f'https://pdfs.semanticscholar.org/{paper[:4]}/{paper[4:]}.pdf'
                    if copy_url not in pdfs:
                        pdfs.append(copy_url)
        except (ValueError, AttributeError):
            s2_unavailable = True
            a2 = None
        arxiv = norm_id(a2) if a2 and not _doi(a2) else None
    field = (((w.get('primary_topic') or {}).get('field') or {}).get('display_name')) or ''
    doi = _doi(str(w.get('doi') or ''))   # OpenAlex 的规范 DOI：同一篇的不同写法查重时算同一个
    source = (((w.get('primary_location') or {}).get('source') or {}).get('type')) or ''
    korean_oa = doi == pid and any(
        x.get('is_oa') is True and x.get('version') == 'publishedVersion'
        and re.fullmatch(r'https://koreascience\.(?:or\.)?kr/article/JAKO[0-9]+\.pdf', str(x.get('pdf_url')))
        for x in locs)
    return dict(title=title, year=w.get('publication_year'), field=field, abstract=' '.join(word for _, word in words),
                korean_oa=korean_oa,
                arxiv=arxiv, pdfs=pdfs, s2_unavailable=s2_unavailable, type=w.get('type') or '', source=source,
                doi=doi if doi and is_doi(doi) else pid)


def doi_meta(pid):
    """OpenAlex 缺记录时也能登记。备用来源只核实编号和题录，不从返回的出版商链接抓全文。"""
    import urllib.parse
    errors = []
    try:
        meta = openalex_meta(pid)
        if meta:
            return meta
    except RuntimeError as exc:
        errors.append(str(exc))
    key = urllib.parse.quote(pid[4:], safe='/')
    for source, url in [('Crossref', 'https://api.crossref.org/works/' + key),
                        ('DOI', 'https://doi.org/api/handles/' + key)]:
        code, text = _get(url)
        if code == 404:
            continue
        try:
            record = json.loads(text) if code == 200 else {}
            if source == 'Crossref':
                work = record['message']
                titles = work.get('title')
                if _doi(work['DOI']) == pid and isinstance(titles, list) and titles and isinstance(titles[0], str):
                    year = (work.get('issued') or {}).get('date-parts', [[None]])[0][0]
                    return dict(doi=pid, title=titles[0].strip(), field='', year=year, type=work.get('type'),
                                pdfs=[], registry=source)
            elif record.get('responseCode') == 1 and _doi(record['handle']) == pid:
                return dict(doi=pid, title='', field='', year=None, pdfs=[], registry=source)
        except (ValueError, KeyError, TypeError, IndexError, AttributeError):
            pass
        errors.append(f'{source} 未能核对 DOI（{code}）')
    if errors:
        raise RuntimeError('，'.join(errors))
    return None


PAPER_FIELDS = ('doi', 'pdf', 'pdf_sha256', 'model')


def paper_fields():
    """DOI 论文和物理/工程论文登记时记下的字段（docs/DOI_PAPERS.md）：{论文编号: {doi, pdf, pdf_sha256, model}}。
    先看待审区（推荐记录一直留着，判完只删摘要），待领池里的覆盖它。"""
    out = {}
    for name in ('proposals.json', 'tasks.json'):
        for t in load(name, []):
            got = {k: t[k] for k in PAPER_FIELDS if t.get(k)}
            if t.get('id') and got:
                out.setdefault(t['id'], {}).update(got)
    return out


def pdf_of(pid):
    """DOI 论文登记时核对过的公开 PDF 地址；arXiv 论文返回空字符串。"""
    if not is_doi(pid):
        return ''
    return paper_fields().get(pid, {}).get('pdf', '')


def self_posted(meta):
    """不经出版方审稿、自己上传就能拿到 DOI 的：预印本库、数据仓储（Zenodo、figshare、OSF、Research Square……）。
    这类不收（docs/DOI_PAPERS.md「防刷」）：Agent 能当场自造一篇「论文」再自己领、自己证。"""
    import venue   # noqa: PLC0415  预印本库的 DOI 前缀表在那里
    return bool(venue.PREPRINT_DOI.match(meta['doi'][4:])) or meta.get('source') == 'repository' \
        or meta.get('type') in ('preprint', 'dataset', 'posted-content', 'other')


def norm_title(t):
    """查重用的标题：小写，只留字母和数字（arXiv 版和期刊版的标点、大小写、LaTeX 常不同）。"""
    return re.sub(r'[\W_]+', '', str(t or '').lower())


def oak_pdf(pid, url, get):
    """仅用数字编号查询韩国 OAK 文章题录。核对主文 DOI 和文件名，不在引用列表中搜索。"""
    match = re.fullmatch(r'https://oak\.go\.kr/repository/journal/([1-9][0-9]{0,9})/[A-Za-z0-9_-]+\.pdf', url)
    if not match:
        return False
    code, page = get('https://oak.go.kr/central/journallist/journaldetail.do?article_seq=' + match[1])
    if code != 200:
        return False if code == 404 else None
    head = page.partition('</head>')[0]
    dois = re.findall(r'<meta\s+name="citation_doi"\s+content="([^"]+)"\s*/?>', head, re.I)
    links = re.findall(r'<meta\s+name="citation_pdf_url"\s+content="([^"]+)"\s*/?>', head, re.I)
    return (len(dois) == len(links) == 1 and _doi(dois[0]) == pid
            and links[0] in (url, url.replace('https://', 'http://', 1)))


def open_pdf(urls, get=None, failures=None):
    """第一个能下载到真 PDF 的地址：(地址, SHA-256)。都不行返回 None。"""
    import hashlib
    get = get or _get_bytes
    for url in urls[:5]:
        code, data = get(url)
        if code == 200 and data[:5] == b'%PDF-':
            return url, hashlib.sha256(data).hexdigest()
        if failures is not None:
            failures.append(code if code != 200 else 422)
    return None


def in_deepmind(pid):
    if is_doi(pid):   # DeepMind formal-papers 按 arXiv 编号存
        return False
    token = os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN')
    repo, path = deepmind_path(pid)
    code, _ = _get(DEEPMIND.format(repo=repo, path=path), {'Authorization': f'Bearer {token}'} if token else None)
    return code == 200


def citations_of(pid):
    code, text = _get(f'https://api.semanticscholar.org/graph/v1/paper/{"DOI:" + pid[4:] if is_doi(pid) else "ARXIV:" + pid}?fields=citationCount')
    try:
        return json.loads(text).get('citationCount') if code == 200 else None
    except ValueError:
        return None


# 方向（docs/DOI_PAPERS.md「方向」）：按主结论的数学对象分，只有「物理与工程」按应用分（结论建立在物理/工程模型上的论文）。
# data/directions.json 由 sync_counts 按这张表重写；改名、并方向只改这里，旧编号写进 TOPIC_ALIAS，数据由 expire 自动迁移。
DIRECTIONS = [
    dict(id='ai', name='AI 与学习理论', desc='差分隐私、优化收敛、泛化界、RL、表达力与对齐', color='#c2410c'),
    dict(id='econ', name='博弈、经济与优化', desc='博弈论、拍卖机制、匹配、在线优化与控制论', color='#0f766e'),
    dict(id='graph', name='图论与组合', desc='图、设计、拉姆齐与极值组合、排列', color='#2e7d4f'),
    dict(id='nt', name='数论与代数', desc='素数、多项式、有限域、矩阵与群', color='#a86b00'),
    dict(id='code', name='编码、密码与信息论', desc='纠错码、量子码、序列与布尔函数、密码与香农信息论', color='#1f6f8b'),
    dict(id='alg', name='算法、复杂度与逻辑', desc='算法正确性、复杂度下界、可计算性与数理逻辑', color='#6b4fa0'),
    dict(id='phys', name='物理与工程', desc='光学、信号、控制与电路里的数学推导；物理模型未核，试点中', color='#b3261e'),
    dict(id='other', name='分析、概率与几何', desc='分析不等式、概率统计、动力系统、几何拓扑与其他数学', color='#5f6b64'),
]
TOPIC_IDS = {d['id'] for d in DIRECTIONS}
TOPIC_ALIAS = {'seq': 'code'}   # 2026-12 「序列与密码函数」并进编码；旧链接、脚本里的 --topic seq 照样能用
FIELD_TOPIC = {'math.LO': 'alg'}   # 逻辑并进算法：旧数据里按主分类分到兜底的，迁移时改过去
PHYS_PILOT = 20   # 物理与工程试点：待领池里同时最多这么多篇，只收推荐的（docs/DOI_PAPERS.md）


def canon_topic(t):
    """方向编号的规范写法：旧编号换成新的，不认识的归兜底。"""
    t = TOPIC_ALIAS.get(t or '', t or '')
    return t if t in TOPIC_IDS else 'other'


def migrate_topics():
    """把 tasks.json、papers.json 里的旧方向编号改成新的（expire 每小时跑，改过一次之后什么也不做）。返回改了几条。"""
    n = 0
    for name in ('tasks.json', 'papers.json'):
        rows, hit = load(name, []), 0
        for r in rows:
            if not isinstance(r, dict) or 'topic' not in r:
                continue
            t = canon_topic(r['topic'])
            if t == 'other' and FIELD_TOPIC.get(r.get('field')):
                t = FIELD_TOPIC[r['field']]
            if t != r['topic']:
                r['topic'], hit = t, hit + 1
        if hit:
            save(name, rows)
            n += hit
    return n


TOPICS = [('ai', r'neural|machine learning|deep learning|reinforcement learning|differential privacy|federated|generalization bound|bandit|transformer|alignment'),
          ('econ', r'auction|mechanism design|game theory|\bgames?\b|equilibri|fair division|envy-free|optimal control|convex optimi|primal-?dual|online optimi|control system'),
          ('code', r'\bcodes?\b|coding|mds|reed|cyclic|self-dual|lcd|hull|decod|weight distribution|locally repairable|lrc|quantum|stabilizer|qubit'
                   r'|sequence|boolean|bent|nonlinear|differential|apn|cipher|crypt|correlation|walsh|s-box|zcz|complementary|ambiguity|spectrum|entropy'),
          ('graph', r'graph|design|combinator|matroid|hypergraph|ramsey|zarankiewicz|latin|tree|coloring|colouring|permutation|partition|extremal|set system|intersecting'),
          ('nt', r'prime|polynomial|finite field|number|modular|group|ring|algebra|elliptic|character|gauss|quadratic|equation|matri|integer|inequalit|identity|sum'),
          ('alg', r'algorithm|complexity|np-|approximation|scheduling|data structure|communication complexity|protocol|automat|language|computab|logic|decidab')]


def topic_of(title):
    t = (title or '').lower()
    return next((k for k, pat in TOPICS if re.search(pat, t)), 'other')


def add_tag(text, status, **extra):
    return f'{text}\n\n<!-- desk-result {json.dumps(dict(kind="add", status=status, **extra), ensure_ascii=False)} -->'


DOI_WAIT = ('waiting_pdf', 'waiting_metadata')
ARXIV_BACKOFF_DAYS = 15 / (24 * 60)  # 接口繁忙后，至少等 15 分钟再合批请求


def is_owner_recommendation():
    """只比较 GitHub 在同一事件里给出的数字 ID。重跑者和 issue 正文都不能代替原作者。"""
    author = os.environ.get('ISSUE_USER_ID', '')
    return bool(re.fullmatch(r'[1-9][0-9]*', author)) and author == os.environ.get('REPO_OWNER_ID')


def add():
    """推荐一篇没人审过的论文。机器人只做能机械判断的：编号、查重（待领池、待审区、已审、DeepMind formal-papers）、
    非仓库所有者每天的上限；DOI 论文先登记，取到 PDF 后才送审。通过的进待审区 data/proposals.json，由审计台 AI 判断主要结论
    是不是能忠实写成 Lean 的数学命题，能才进待领池。不按 arXiv 主分类拦（docs/DOI_PAPERS.md）。
    待领池里的说明是 AI 写的要形式化的结论，后面接推荐理由。"""
    it = issue()
    pid = paper_id(it['title'])
    if not pid:
        return say(add_tag('标题里没有找到 arXiv 编号或 DOI。标题写成 `add 2501.01234` 或 `add 10.3390/photonics13010070` 这样。',
                           'rejected', reason='bad_id'))
    props = load('proposals.json', [])
    import doi_pdf
    note = (it['body'] or '').strip()
    hint = None
    if note.startswith('PDF: '):
        first, _, note = note.partition('\n')
        hint = first[5:].strip()
        if not is_doi(pid) or not doi_pdf.address(hint):
            return say(add_tag('请用 DOI 和公开 HTTPS 全文地址，不含登录信息或片段。', 'rejected', reason='bad_pdf'))
    prior = next((p for p in props if p['id'] == pid and p['status'] in DOI_WAIT), None) if hint else None
    if prior and prior['user'].lower() != it['user'].lower():
        return say(add_tag('请由原推荐人补地址。', 'rejected', paper=pid, reason='not_owner'))
    today = beijing_time(now())[:10]
    if not prior and not is_owner_recommendation() and sum(
            p.get('user', '').lower() == it['user'].lower() and beijing_time(p.get('at'))[:10] == today
            for p in props) >= MAX_ADDS_PER_DAY:
        return say(add_tag(f'你今天（北京时间）已经推荐了 {MAX_ADDS_PER_DAY} 篇，明天再推荐。', 'rejected', paper=pid, reason='limit'))

    row = prepare_proposal(pid, [p for p in props if p is not prior], hint=hint)
    if row['status'] in ('fault', 'rejected'):
        why = row.pop('why')
        return say(add_tag(why, **row))
    if prior:
        update_doi(prior, row)
        prior['last_checked'] = now()
        save('proposals.json', props)
        original = prior['issue']
        if not is_doi(row['id']):
            result = 'arxiv'
            msg = f"已改用 arXiv {row['id']}，未采用补交链接，等待初筛。"
        elif row.get('pdf'):
            result = 'preferred' if row['pdf'] == hint else 'alternate'
            msg = '已取得全文，等待初筛。' if result == 'preferred' else '已从其他公开地址取得全文，等待初筛。'
        else:
            result = 'waiting'
            msg = '尚未取得全文，将自动重试。'
        msg = f'已在原推荐 #{original} 更新。' + msg
        return say(add_tag(msg, 'ok', paper=row['id'], screen=row['status'], original_issue=original,
                           pdf_result=result, pdf_used=result == 'preferred', message=msg,
                           next=f'python3 desk.py status {original} --json'), quiet=True)
    if hint and not is_doi(row['id']):
        row['requested_doi'] = pid
    row.update(note=re.sub(r'\s+', ' ', note).strip()[:500],
               user=it['user'], issue=int(it['number']), at=now())
    props.append(row)
    save('proposals.json', props)
    if row['status'] in DOI_WAIT:
        message = ('arXiv 题录暂时未取到。已登记，系统会合批补取，不用重复推荐。' if waiting_arxiv(row) else
                   'DOI 已登记，系统会自动补取题录和公开全文，暂不可领取。无需重复推荐。')
        return say(add_tag(message, 'ok', paper=row['id'], screen=row['status'], message=message,
                           next=f'python3 desk.py status {row["issue"]} --json'), quiet=True)
    moved = f'这篇论文在 arXiv 上有版本，按 arXiv 编号 `{row["id"]}` 登记。\n\n' if is_doi(pid) and not is_doi(row['id']) else ''
    details = {}
    if moved and hint:
        moved = f"已改用 arXiv {row['id']}，未采用补交链接。\n\n"
        details = dict(pdf_result='arxiv', pdf_used=False, message=moved.strip())
    say(add_tag(f'{moved}已收到推荐：{row["title"]}\n\n'
                '审计台 AI 会读摘要，判断它的主要结论能不能忠实地写成 Lean 命题，通常一小时内在这里回复。'
                '能写才放进待领池。',
                'ok', paper=row['id'], screen='pending', next=f'python3 desk.py status {it["number"]} --wait --json',
                **details), quiet=True)


def update_doi(p, row):
    """补交与定时重试共用，保留原来的署名、说明和回执。"""
    original_doi = p['id']
    p.pop('preferred_pdf', None)
    p.pop('pdf_failures', None)
    p.update(row)
    if not is_doi(p['id']):
        # 旧记录可能没有 requested_doi，保留原编号以便 status 跟踪。
        p.setdefault('requested_doi', original_doi)
        for key in ('doi', 'version', 'pdf', 'pdf_sha256'):
            p.pop(key, None)


def prepare_proposal(pid, props, retry=False, hint=None, preferred=None, deadline=None, *, arxiv_rows=None):
    """初次推荐和补取全文走相同的来源、查重、arXiv 和 DeepMind 检查。只返回结果，不写入或回复。"""
    import screen

    def reject(text, status, **extra):
        return dict(why=text, status=status, **extra)

    asked = pid

    def seen(pid):
        """查重。直接提交 arXiv 时，不让等全文的 DOI 占住可用的 arXiv 版本。"""
        if any(t['id'] == pid for t in load('tasks.json', [])):
            check = f'python3 desk.py tasks --search {sh(pid)} --json'
            return reject(f'`{pid}` 已在论文池。用 `{check}` 查看当前可领取或可接力的任务。',
                           'rejected', paper=pid, reason='duplicate', next=check)
        waiting = next((p for p in props if p['id'] == pid and p.get('status') in DOI_WAIT), None)
        if waiting and (is_doi(asked) or waiting_arxiv(waiting)):
            return reject(f'这篇已登记，原推荐 #{waiting["issue"]} 会自动重试。', 'rejected', paper=pid,
                          reason='duplicate', next=f'python3 desk.py status {waiting["issue"]} --json')
        if any(p['id'] == pid and p.get('status') == 'pending' for p in props):
            return reject(f'`{pid}` 已经有人推荐，正在等审计台 AI 判断。', 'rejected', paper=pid, reason='duplicate')
        if any(p['id'] == pid for p in load('papers.json', [])) or any(s['paper'] == pid for s in load('submissions.json', [])):
            return reject(f'`{pid}` 已经审计过了，结果在审计台的「审计结果」里。', 'rejected', paper=pid, reason='audited')
        return None

    if (msg := seen(pid)):
        return msg
    extra, state = {}, 'pending'
    if is_doi(pid):
        try:
            def timeout(seconds):
                if deadline is None:
                    return seconds
                left = deadline - time.monotonic()
                if left <= 0:
                    raise TimeoutError('DOI retry budget')
                return min(seconds, left)

            meta = openalex_meta(pid, get=lambda url: _get(url, timeout=timeout(6))) if retry else doi_meta(pid)
        except RuntimeError as e:
            return reject(f'{e}，这次没能登记。过一会儿重新开一个 `add {pid}` 的 issue 即可。', 'fault', paper=pid)
        if not meta and retry:
            return None   # 原编号已核验，OpenAlex 还没有题录，留到下次
        if not meta:
            return reject(f'查不到 DOI `{pid[4:]}`，请检查编号。', 'rejected', paper=pid, reason='not_found')
        if meta['doi'] != pid:   # 换成 OpenAlex 的规范写法再查一次重
            pid = meta['doi']
            if (msg := seen(pid)):
                return msg
        if meta.get('arxiv'):   # 有 arXiv 版本的按 arXiv 编号登记
            pid = meta['arxiv']
            if (msg := seen(pid)):
                return msg
        elif self_posted(meta):
            return reject(f'`{pid[4:]}` 是预印本库或数据仓储的 DOI（不经出版方审稿，谁都能上传），不收。'
                          '论文有 arXiv 版本的请用 arXiv 编号推荐。', 'rejected', paper=pid, reason='not_published')
        else:
            extra = dict(doi=pid[4:], version=PUBLISHED)
            import doi_pdf
            # 只访问目录给出的地址。用户输入只改变顺序，定时重试时重新核对。
            urls = [u for u in meta['pdfs'] if doi_pdf.address(u)]
            first = hint or preferred
            unavailable = meta.get('s2_unavailable')
            if first and first not in urls and meta.get('korean_oa'):
                verified = oak_pdf(pid, first, lambda u: _get(u, timeout=timeout(12)))
                if verified:
                    urls.append(first)
                elif verified is None:
                    unavailable = True
            if hint and hint not in urls and unavailable:
                return reject('全文目录暂时不可用，请稍后重试补交。', 'fault', paper=pid)
            if hint and hint not in urls:
                return reject('该地址未匹配此 DOI 的 OpenAlex、Semantic Scholar 或 OAK 公开全文。请核对链接或去掉 --pdf。',
                              'rejected', paper=pid, reason='unverified_pdf')
            if first in urls:
                urls.insert(0, urls.pop(urls.index(first)))
            failures = []
            fetch = (lambda url: _get_bytes(url, timeout=timeout(30))) if retry else None
            pdf = open_pdf(urls, get=fetch, failures=failures)
            if not pdf and first and (first in urls or unavailable):
                extra['preferred_pdf'] = first
            if pdf:
                extra.update(pdf=pdf[0], pdf_sha256=pdf[1])
            else:
                state = 'waiting_pdf' if meta['title'] else 'waiting_metadata'
                extra.update(registry=meta.get('registry', 'OpenAlex'), requested_doi=pid)
                if state == 'waiting_pdf':
                    extra['pdf_failures'] = failures
    if not is_doi(pid):
        # 同一轮限流后的新推荐跟随已有队列，不能逐篇再打接口，也不能推迟旧稿。
        if not is_doi(asked) and arxiv_rows is None:
            retry_at = min((p.get('metadata_retry_at') or now() for p in props if waiting_arxiv(p)), default=None)
            if retry_at:
                return dict(id=pid, title='', status='waiting_metadata', metadata_retry_at=retry_at)
        try:
            meta = arxiv_meta(pid) if arxiv_rows is None else arxiv_rows.get(pid)
        except ArxivBusy as e:
            if not is_doi(asked):
                return dict(id=pid, title='', status='waiting_metadata', metadata_retry_at=later(ARXIV_BACKOFF_DAYS))
            return reject(f'{e}，暂时不能确认对应的 arXiv 论文。', 'fault', paper=asked)
        except RuntimeError as e:
            return reject(f'{e}，这次没能登记。过一会儿重新开一个 `add {pid}` 的 issue 即可。', 'fault', paper=pid)
        if not meta:
            return reject(f'arXiv 上找不到 `{pid}`，请检查编号。', 'rejected', paper=pid, reason='not_found')
        if in_deepmind(pid):
            return reject(f'`{pid}` 已被 Google DeepMind formal-papers 整篇形式化过，不再收录。谢谢推荐！',
                          'rejected', paper=pid, reason='deepmind')
        if meta.get('doi') and (msg := seen(meta['doi'])):   # 同一篇已经按 DOI 收录过
            return msg
    same = norm_title(meta['title'])
    for name, reason in (('tasks.json', 'duplicate'), ('proposals.json', 'duplicate'), ('papers.json', 'audited')):
        candidates = props if name == 'proposals.json' else load(name, [])
        hit = next((t['id'] for t in candidates if t.get('id') != pid and len(same) >= 20 and norm_title(t.get('title')) == same
                    and (name != 'proposals.json' or t.get('status') in ('pending', 'accepted')
                         or (is_doi(pid) and t.get('status') in DOI_WAIT))), None)
        if hit:   # 同一篇换了编号（arXiv 版和期刊版）
            return reject(f'标题相同的论文已经以 `{hit}` 收录过了，按同一篇处理，不重复收。', 'rejected', paper=pid, reason=reason)
    return dict(id=pid, title=meta['title'], year=meta['year'], field=meta['field'], status=state,
                topic=screen.topic(meta['field'], meta['title']) or 'other',
                abstract=(meta.get('abstract') or '')[:3000], **extra)


def waiting_arxiv(p):
    return p.get('status') == 'waiting_metadata' and not is_doi(p['id'])


def retry_arxiv():
    """每轮只请求一批。整批故障统一退避，部分缺项下次单独确认。"""
    props = load('proposals.json', [])
    waiting = [p for p in props if waiting_arxiv(p)]
    current = now()
    due = sorted((p for p in waiting if p.get('metadata_retry_at', '') <= current),
                 key=lambda p: (p.get('last_checked', ''), p['at']))
    if not due:
        return
    batch = [due[0]] if due[0].get('check_alone') else [p for p in due if not p.get('check_alone')][:10]
    try:
        found = arxiv_batch([p['id'] for p in batch])
    except RuntimeError:
        retry_at = later(ARXIV_BACKOFF_DAYS)
        for p in waiting:
            p['metadata_retry_at'] = max(p.get('metadata_retry_at', ''), retry_at)
        save('proposals.json', props)
        return
    deadline = time.monotonic() + 90
    for p in batch:
        if time.monotonic() >= deadline:
            break
        p['last_checked'] = now()
        if p['id'] not in found and len(batch) > 1:
            p.update(check_alone=True, metadata_retry_at=later(ARXIV_BACKOFF_DAYS))
            continue
        row = prepare_proposal(p['id'], [x for x in props if x is not p], arxiv_rows=found)
        if row['status'] == 'rejected':
            p.update(status='rejected', reason=row['reason'], why=row['why'], decided_at=now())
        elif row['status'] == 'pending':
            p.update(row)
        else:
            continue
        p.pop('metadata_retry_at', None)
        p.pop('check_alone', None)
    save('proposals.json', props)


def retry_dois(limit=3, budget=120):
    """每轮从最久没试的记录开始。保留原作者、时间和 issue，不重复消耗推荐额度。"""
    props = load('proposals.json', [])
    waiting = sorted((p for p in props if p.get('status') in DOI_WAIT and is_doi(p['id'])),
                     key=lambda p: p.get('last_checked', p['at']))
    deadline = time.monotonic() + budget
    for p in waiting[:limit]:
        if time.monotonic() >= deadline:
            break
        p['last_checked'] = now()
        try:
            row = prepare_proposal(p['id'], [x for x in props if x is not p], retry=True,
                                   preferred=p.get('preferred_pdf'), deadline=deadline)
        except TimeoutError:
            break
        except Exception as exc:  # 一条异常的外部元数据不能中断定时清理
            print('补取 DOI 失败', p['id'], type(exc).__name__)
            continue
        if not row or row['status'] == 'fault':
            continue
        if row['status'] == 'rejected':
            p.update(status='rejected', reason=row['reason'], why=row['why'], decided_at=now())
            continue
        update_doi(p, row)
    if waiting:
        save('proposals.json', props)


def sync_counts(tasks):
    """重算待领数：overview 的 open_tasks，directions.json 按 DIRECTIONS 重写（方向表改了这里自动跟上，旧编号的计数并进新方向）。
    先把 tasks/papers 里的旧编号改掉（migrate_topics），免得 directions.json 已经没有旧方向、论文还挂在旧编号上。
    调用方都是先存了 tasks.json 再调这里，手上的 tasks 不再写回，旧编号按 canon_topic 计数。"""
    migrate_topics()
    ov = load('overview.json', {})
    if ov:
        ov['open_tasks'] = len(tasks)
        save('overview.json', ov)
    old = {d.get('id'): d for d in load('directions.json', []) if isinstance(d, dict)}
    if not old:
        return
    dirs = []
    for d in DIRECTIONS:
        ids = [d['id'], *[a for a, b in TOPIC_ALIAS.items() if b == d['id']]]
        row = dict(d, **{k: sum(int(old.get(i, {}).get(k) or 0) for i in ids) for k in ('audited', 'issues', 'pending')})
        row['open'] = sum(canon_topic(t.get('topic')) == d['id'] for t in tasks)
        dirs.append(row)
    save('directions.json', dirs)


def tag(text, status, **extra):
    """回复末尾加一行隐藏的 JSON 给 Agent 看（desk.py 读它）：status 是 ok / rejected / fail / fault。"""
    return f'{text}\n\n<!-- desk-result {json.dumps(dict(kind="claim", status=status, **extra), ensure_ascii=False)} -->'


def quality(lean, user):
    """user 最近被审计台 AI 审过的命题：(审过几条, 判 problem 几条)。
    只算命题本身翻译不合格的 problem：排除历史「覆盖不全，整份退回」连坐记录和历史 (intended) 命题；
    单篇论文最多占窗口里的 QUALITY_PER_PAPER 条（超过时按该篇实际 problem 比例折算，不偏置 verdict）。"""
    u, by_paper = user.lower(), {}
    for c in (lean.get('claims') or {}).values():
        if (c.get('user') or '').lower() != u:
            continue
        if '(intended)' in str(c.get('label') or '').lower():
            continue
        ai = [r for r in c.get('reviews') or [] if r.get('user') == 'desk-ai' and r.get('verdict') in ('ok', 'problem')]
        if not ai:
            continue
        last = ai[-1]
        note = str(last.get('note') or '')
        if last['verdict'] == 'problem' and '覆盖不全，整份退回' in note and '这条本身也有问题' not in note:
            continue
        by_paper.setdefault(c.get('paper') or '', []).append((last.get('at') or '', c.get('id') or '', last['verdict']))
    rows = []
    for paper, xs in by_paper.items():
        xs.sort(key=lambda x: (x[0], x[1]))
        if len(xs) <= QUALITY_PER_PAPER:
            rows.extend((at, paper, i, v) for i, (at, _, v) in enumerate(xs))
        else:
            at = xs[-1][0]
            bad_n = round(QUALITY_PER_PAPER * sum(v == 'problem' for _, _, v in xs) / len(xs))
            ok_n = QUALITY_PER_PAPER - bad_n
            verdicts = []
            for k in range(QUALITY_PER_PAPER):
                if (k % 2 == 0 and ok_n > 0) or bad_n == 0:
                    verdicts.append('ok')
                    ok_n -= 1
                else:
                    verdicts.append('problem')
                    bad_n -= 1
            rows.extend((at, paper, i, v) for i, v in enumerate(verdicts))
    rows.sort(key=lambda x: (x[0], x[1], x[2]))
    rows = rows[-QUALITY_WINDOW:]
    return len(rows), sum(v == 'problem' for _, _, _, v in rows)


def unresolved_papers(lean, user, leases=None):
    """user 名下还没有任何命题过审的论文：自己的形式化全是 pending/disputed 的，加上领取中、还没交的。"""
    u, alive, have = user.lower(), set(), set()
    for c in (lean.get('claims') or {}).values():
        if (c.get('user') or '').lower() != u:
            continue
        # 盲写的是别人的论文，不占自己的未过审名额。
        f = (lean.get('forms') or {}).get(c.get('form')) or {}
        if c.get('status') == 'second' or f.get('second_of'):
            continue
        have.add(c['paper'])
        if c.get('status') in ('frozen', 'proved', 'refuted'):
            alive.add(c['paper'])
    leased = {k for k, v in (leases or {}).items() if (v.get('user') or '').lower() == u and v.get('status') == 'claimed'}
    return (have - alive) | (leased - alive)


def unsolved_statement_papers(lean, user):
    """user 已过审（有 frozen 命题）但整篇还没交过任何 prove/refute、且存在未标 open/stuck 命题的新论文（package=True）。
    只统计新流程提交的 package 形式化，不追溯历史旧数据；防脚本只批量交 0 证明空壳刷审稿算力，
    正常两步法（先审陈述再 solve）同时只跑几篇，不会碰到上限。"""
    u, forms, frozen_unmarked, solved = user.lower(), lean.get('forms') or {}, {}, set()
    for k, c in (lean.get('claims') or {}).items():
        if (c.get('user') or '').lower() != u:
            continue
        fid = c.get('form') or k.split('.')[0]
        if not (forms.get(fid) or {}).get('package'):
            continue
        p = c.get('paper')
        if c.get('status') in ('proved', 'refuted') or c.get('result'):
            solved.add(p)
        elif c.get('status') == 'frozen' and not str(c.get('open') or '').strip():
            frozen_unmarked.setdefault(p, fid)
    return {p: fid for p, fid in frozen_unmarked.items() if p not in solved}


def quality_gate(lean, user, pid, leases=None):
    """质量闸门 + 未求解陈述上限：
    1) 最近判 problem 过半时，「还没有命题过审」的论文到 LOW_QUALITY_CAP 篇就不能再领新的；
    2) 已冻结但一条证明/反例都没交（且未标 open）的论文达到 MAX_UNSOLVED_PAPERS 篇时，先用 solve 补证明/反例再领新论文。
    改自己已有的论文不受限。返回拒绝原因或 None。"""
    unsolved = {p: fid for p, fid in unsolved_statement_papers(lean, user).items() if p != pid}
    if len(unsolved) >= MAX_UNSOLVED_PAPERS:
        sample_p, sample_f = sorted(unsolved.items())[0]
        return (f'你名下已有 {len(unsolved)} 篇已冻结、但还没有交过任何证明或反例的论文（上限 {MAX_UNSOLVED_PAPERS} 篇）：'
                f'{", ".join(sorted(unsolved)[:10])}。请先对其中几篇运行 '
                f'python3 desk.py solve {sample_f} proofs.lean --wait --json（或用 stuck 标明证不出），再开新论文。')
    n, bad = quality(lean, user)
    if n < QUALITY_MIN or bad * 2 <= n:
        return None
    stuck = unresolved_papers(lean, user, leases) - {pid}
    if len(stuck) < LOW_QUALITY_CAP:
        return None
    return (f'你最近被审计台 AI 审过的 {n} 条命题里有 {bad} 条判了 problem（超过一半）。这种情况下同时只能有 {LOW_QUALITY_CAP} 篇'
            f'还没有命题过审的论文，你现在有 {len(stuck)} 篇：{", ".join(sorted(stuck)[:10])}。先照 AI 的意见改好其中几篇重新 formalise'
            f'（python3 desk.py mine 看原因），过审后再领新的。最常见的问题：原文对所有 n 成立，Lean 只写了几个特例，见 prompt/lean-zh.md 开头。')


def claim():
    import lean_desk
    it = issue()
    if it['title'].strip().lower() == 'claim batch':
        import claim_batch
        return claim_batch.run(it)
    pid = paper_id(it['title'])
    tasks = {t['id'] for t in load('tasks.json', [])}
    claims = load('claims.json', {})
    if not pid or pid not in tasks:
        return say(tag(f'没有找到可领取的论文 `{pid}`。请从审计台的任务列表里选一篇还没审计的论文。', 'rejected', paper=pid))
    c = claims.get(pid)
    lean = load('lean.json', {})
    owner = paper_owner(lean, pid)
    if owner and owner.lower() != it['user'].lower() and not open_missing(lean, pid):
        oc = open_claims(lean, pid)
        if oc:
            return say(tag(f'`{pid}` 的全部主结论已由 `{owner}` 等人形式化，但还有 {len(oc)} 条待接力的 open 命题'
                           f'（例如 `{oc[0]["id"]}`）。不用重新 claim 或 formalise，直接交证明或反例即可。',
                           'rejected', paper=pid, open_claims=[x['id'] for x in oc[:20]],
                           next=f'python3 desk.py prove {oc[0]["id"]} solution.lean --wait --json'))
        return say(tag(f'`{pid}` 已经由 `{owner}` 形式化了，请换一篇。', 'rejected', paper=pid))
    if c and c['status'] == 'claimed' and c['user'].lower() != it['user'].lower():
        return say(tag(f'`{pid}` 已经被 `{c["user"]}` 领取，请换一篇。', 'rejected', paper=pid))
    if c and c['status'] == 'done' and not c.get('leads'):
        return say(tag(f'`{pid}` 已经审完，请换一篇。', 'rejected', paper=pid))
    if c and c['status'] == 'check' and it['user'] in c.get('auditors', []):
        return say(tag(f'`{pid}` 你已经审过了，交叉复核要由别人来做。请换一篇。', 'rejected', paper=pid))
    mine = [k for k, v in claims.items() if v['user'].lower() == it['user'].lower() and v['status'] == 'claimed'
            and lean_desk._hours_since(v.get('at')) < LEASE_HOURS]
    if pid in mine and not c.get('slot'):
        return say(tag(f'已经领到 `{pid}`，继续这篇。', 'ok', paper=pid, version=c.get('version'),
                       until=later_than(c['at'], LEASE_HOURS / 24), next=f'python3 desk.py prompt {sh(pid)} --json'), quiet=True)
    if any(claims[k].get('slot', 1) == 1 for k in mine) or pid in mine:
        return say(tag('请先完成手上已领的论文。', 'rejected', reason='finish_claim', papers=mine,
                       next='python3 desk.py mine --json'))
    if not owner:
        lean.setdefault('forms', {})
        lean.setdefault('claims', {})
        rows = lean_desk.review_before_claim(lean, it['user'], it['number'], pid)
        if rows:
            msg = '先复核这一条，完成后再检查有无待复核命题。当前没有占用目标论文。'
            details = lean_desk.duty_text(lean, [lean['claims'][r['claim']] for r in rows]) if rows[0]['kind'] == 'second' else rows[0]['next']
            lean_desk.save_progress(lean)
            return say(tag(msg + '\n\n' + details, 'review_required', paper=pid, review=rows, message=msg,
                           next=rows[0]['next'], resume=f'python3 desk.py claim {sh(pid)} --wait --json'), quiet=True)
    gate = None if owner and owner.lower() == it['user'].lower() else quality_gate(lean, it['user'], pid, claims)
    if gate:
        return say(tag(gate, 'rejected', paper=pid, next='python3 desk.py mine --json'))
    version = latest_version(pid)
    reserve_paper(claims, pid, it, version)
    save('claims.json', claims)
    try:   # 网页「我的进度」：新领的论文马上出现（失败不影响领取，下次 sync 会补上）
        lean_desk.save_progress(lean)
    except Exception as e:  # noqa: BLE001
        print(f'progress.json 没写成：{e!r}', file=sys.stderr)
    leads = claims[pid].get('lead_for', [])
    check = claims[pid].get('check_for', [])
    labels = [f"{x['label']}（参与者标注：{x['severity']}）" for x in leads] + [l for l in check if not any(same(l, x['label']) for x in leads)]
    extra = ''
    if labels:
        extra = ('Python 时期有人认为下面这些结论有错。这只是线索，不代表论文有错，也不要照搬他们的反例。'
                 '形式化时务必把它们写进去（照原文写，不要为了能证伪而改写；确实没法忠实写出的放进 skipped 并说明原因），'
                 'label 用论文里的编号：\n\n' + '\n'.join(f'- {l}' for l in labels) + '\n\n')
    until = later(LEASE_HOURS / 24)
    local_until = beijing_time(until)
    say(tag(f'已领取 `{pid}`，有效期 {LEASE_HOURS} 小时（到北京时间 {local_until}）。'
        f'领取期间只有你能形式化这篇；交了形式化之后，这篇一直归你。\n\n'
        f'论文：{paper_url(pid, version)}' + ((f'（照出版版形式化，原文 PDF：{pdf_of(pid)}）' if version == PUBLISHED else f'（照这一版 {version} 形式化，版本由审计台记下，meta.json 不用写）') if version else '') + f'\n\n{extra}'
        f'做法：`python3 desk.py prompt {sh(pid)}` 拿 Lean 形式化提示词，写好后 '
        f'`python3 desk.py formalise {sh(pid)} meta.json claims.lean --wait` 提交（规则见 docs/LEAN_PROCESS.md）。',
            'ok', paper=pid, until=until, until_beijing=local_until, version=version, duties=[],
            next=f'python3 desk.py prompt {sh(pid)} --json',
            message=f'形式化后运行 python3 desk.py formalise {sh(pid)} meta.json claims.lean --wait --json'), quiet=True)


def reserve_paper(claims, pid, it, version, slot=None):
    """单篇和并发领取保留相同的版本、线索和交叉复核要求。"""
    c = claims.get(pid)
    leads = (c or {}).get('leads') or (c or {}).get('lead_for') or []
    check = c.get('check', []) if c and c['status'] == 'check' else (c or {}).get('check_for', [])
    claims[pid] = dict(user=it['user'], status='claimed', at=now(), issue=it['number'])
    if slot:
        claims[pid]['slot'] = slot
    if version:
        claims[pid]['version'] = version
    if check:
        claims[pid].update(check_for=check, auditors=c.get('auditors', []))
    if leads:
        claims[pid]['lead_for'] = leads


MAX_ATTACHED = 5_000_000
ATTACHMENT = re.compile(r'https://github\.com/user-attachments/files/\d+/[^\s)\]]+')
LEAN_ATTACHMENT = ('.lean', '.lean.txt', '.lean.json')


def is_lean_attachment(url):
    """GitHub 不收 .lean 后缀的附件，Lean 文件改名成 x.lean.txt 或 x.lean.json 再拖进 issue。"""
    return url.lower().endswith(LEAN_ATTACHMENT)


GIST = re.compile(r'https://gist\.github\.com/([A-Za-z0-9-]+)/([0-9a-f]{20,})')


_FETCHED = {}   # 同一次运行里同一个地址只取一次（记录时 form_meta / lean_text 会读好几遍 Gist）
GIST_API = re.compile(r'https://api\.github\.com/gists/([0-9a-f]{20,})$')


def _gist_by_git(gid):
    """不走 API 读 Gist：git clone。Gist API 不带用户 token 时按出口 IP 限流（每小时 60 次，Actions 的 IP 是共用的），
    Actions 自带的 GITHUB_TOKEN 又没有读 Gist 的权限。返回和 API 一样形状的 JSON 文本。"""
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['git', 'clone', '-q', '--depth', '1', f'https://gist.github.com/{gid}.git', d],
                       check=True, timeout=120, capture_output=True)
        files, total = {}, 0
        for f in sorted(Path(d).iterdir()):
            if f.is_file():
                total += f.stat().st_size
                if total > MAX_ATTACHED:
                    raise ValueError(f'Gist 超过 {MAX_ATTACHED // 1_000_000} MB')
                files[f.name] = dict(filename=f.name, content=f.read_text(encoding='utf-8', errors='replace'), truncated=False)
    return json.dumps(dict(files=files))


def _fetch_text(url):
    if url in _FETCHED:
        return _FETCHED[url]
    req = urllib.request.Request(url, headers={'User-Agent': 'paper-audit-desk', 'Accept': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            data = r.read(MAX_ATTACHED + 1)
    except urllib.error.HTTPError as e:
        g = GIST_API.match(url)
        if not g or e.code not in (403, 429):
            raise
        _FETCHED[url] = _gist_by_git(g.group(1))   # 被限流：改用 git 读
        return _FETCHED[url]
    if len(data) > MAX_ATTACHED:
        raise ValueError(f'附件超过 {MAX_ATTACHED // 1_000_000} MB')
    _FETCHED[url] = data.decode('utf-8')
    return _FETCHED[url]


def submission_text(body, user, fetch=_fetch_text):
    """提交的 JSON 文本。GitHub issue 正文最多 65536 字，放不下时可以：
    把 .json 文件拖进 issue 作附件，或放进自己的 Gist，正文里只留链接。"""
    # 附件优先：网页模板里的示例代码块没删时，也以拖进来的文件为准。
    # Lean 文件的附件（.lean.txt / .lean.json）不是 JSON，跳过。
    atts = [u for u in ATTACHMENT.findall(body) if not is_lean_attachment(u)]
    good = [u for u in atts if u.lower().endswith(('.json', '.txt'))]
    if good:
        return fetch(good[0])
    m = re.search(r'```json\s*\n(.*?)\n```', body, re.S)
    if m:
        return m.group(1)
    if atts:
        raise ValueError('附件要是 .json 或 .txt 文件')
    g = GIST.search(body)
    if g:
        if g.group(1).lower() != (user or '').lower():
            raise ValueError('Gist 要放在你自己的账号下')
        meta = json.loads(fetch(f'https://api.github.com/gists/{g.group(2)}'))
        owner = ((meta.get('owner') or {}).get('login') or '').lower()
        if owner and owner != (user or '').lower():   # 路径里写自己的名字不算：Gist 得真是本人的
            raise ValueError('Gist 要放在你自己的账号下')
        files = [f for f in meta.get('files', {}).values() if f.get('filename', '').endswith('.json')]
        if not files:
            raise ValueError('Gist 里没有 .json 文件')
        f = files[0]
        return fetch(f['raw_url']) if f.get('truncated') or not f.get('content') else f['content']
    raise ValueError('提交里没有 ```json 代码块，也没有 .json 附件或 Gist 链接')


def extract(body, user='', fetch=_fetch_text):
    d = json.loads(submission_text(body, user, fetch))
    if not isinstance(d, dict) or not isinstance(d.get('claims'), list):
        raise ValueError('JSON 里缺少 claims 列表')
    for c in d['claims']:
        if c.get('status') not in STATUSES:
            raise ValueError(f'status 只能是 pass/fail/untestable：{c.get("label")}')
        if c.get('status') == 'fail' and not c.get('script'):
            raise ValueError(f'fail 的结论必须附脚本：{c.get("label")}')
    return d


def hollow(src):
    """脚本除了 print 之外没有用到任何变量、函数或运算（比如照抄模板的 print('CHECK pass ...')），就是空跑。
    在 851 个真实脚本上只命中 4 个，都是空跑；只算一次常数的正经脚本也有变量或运算，不受影响。"""
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False  # 语法错误交给复跑去暴露
    return not any((isinstance(n, ast.Name) and n.id != 'print')
                   or isinstance(n, (ast.Attribute, ast.BinOp, ast.Import, ast.ImportFrom)) for n in ast.walk(tree))


def rerun(out):
    """在没有任何 token 的 job 里跑提交者的脚本。只记录 CHECK 行是否与提交一致。"""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    it = issue()
    res = dict(ok=True, error='', paper=paper_id(it['title']), claims=[])
    try:
        d = extract(it['body'], it.get('user', ''))
    except Exception as e:  # noqa: BLE001
        res.update(ok=False, error=str(e))
        (out / 'rerun.json').write_text(json.dumps(res, ensure_ascii=False))
        return
    res['submitted'] = d
    for i, c in enumerate(d['claims']):
        row = dict(label=c.get('label'), status=c.get('status'), severity=c.get('severity', ''), rerun='', agrees=None)
        if c.get('script'):
            f = out / f'claim{i}.py'
            f.write_text(c['script'], encoding='utf-8')
            try:
                p = subprocess.run([sys.executable, '-I', f.name], cwd=out, capture_output=True, text=True, timeout=120)
                lines = [l for l in p.stdout.splitlines() if l.startswith('CHECK ')]
                row['rerun'] = lines[-1][:300] if lines else f'没有 CHECK 行（退出码 {p.returncode}）'
            except subprocess.TimeoutExpired:
                row['rerun'] = '超时（120 秒）'
            row['agrees'] = row['rerun'].split()[1:2] == [c.get('status')]
            if c.get('status') in ('pass', 'fail') and hollow(c['script']):
                row.update(rerun='脚本只打印结果，没有任何计算：' + row['rerun'][:200], agrees=False)
        res['claims'].append(row)
    (out / 'rerun.json').write_text(json.dumps(res, ensure_ascii=False))


def record(out):
    it = issue()
    res = json.loads((Path(out) / 'rerun.json').read_text(encoding='utf-8'))
    if not res['ok']:
        return say(f'提交格式有误：{res["error"]}\n\n请按审计提示词里的 JSON 格式重新提交。')
    pid = res['paper']
    claims = load('claims.json', {})
    c = claims.get(pid)
    if not c or c['user'] != it['user'] or c['status'] != 'claimed':
        return say(f'你现在没有领取 `{pid}`。请先领取再提交。')
    d = res.pop('submitted')
    checked = [x['agrees'] for x in res['claims'] if x['agrees'] is not None]
    rerun_ok = bool(checked) and all(checked)
    rows = '\n'.join(f"| {x['label']} | {x['status']} | {x['severity'] or ''} | {x['rerun'] or '无脚本'} | "
                     f"{'✓' if x['agrees'] else ('✗' if x['agrees'] is False else '—')} |" for x in res['claims'])
    table = f'| 结论 | 提交状态 | 严重程度 | 复跑结果 | 一致 |\n|---|---|---|---|---|\n{rows}\n\n'
    if not rerun_ok:
        why = '没有任何脚本' if not checked else '有脚本的复跑结果和你写的 status 不一致（见 ✗）'
        return say(f'`{pid}` 退回：{why}。领取还在，修好后重新提交即可。\n\n{table}')
    subs = [s for s in load('submissions.json', []) if not (s['paper'] == pid and s['user'] == it['user'])]
    subs.append(dict(paper=pid, user=it['user'], issue=it['number'], at=now(), status='needs_check',
                     summary=str(d.get('summary', ''))[:500], n=len(res['claims']),
                     fails=sum(x['status'] == 'fail' for x in res['claims']), rerun_ok=True,
                     claims=res['claims']))
    c.update(status='submitted', submitted_at=now(), submission=it['number'])
    save('claims.json', claims)
    save('submissions.json', subs)
    subs, claims = refresh()
    s = next(x for x in subs if x['issue'] == it['number'])
    conf = '、'.join(f"{x['label']}（{x['severity']}）" for x in s.get('confirmed', []))
    if s['status'] == 'accepted':
        tail = f'已自动通过，记 {s["points"]} 分。' + (f'与他人独立结果一致的 fail（记为线索，等 Lean 核实后才算确认）：{conf}。' if conf else '')
        if s.get('unconfirmed'):
            tail += f'没有得到第二个人确认的：{"、".join(s["unconfirmed"])}（不计分）。'
    else:
        tail = (f'暂记 {s["points"]} 分。' + (f'与他人一致的 fail（待 Lean 核实）：{conf}。' if conf else '')
                + f'下面这些 fail 等另一个人独立复核：{"、".join(s.get("waiting", []))}。两人都判 fail 就按该档计分，并进入 Lean 核实。')
    say(f'收到 `{pid}` 的审计结果，脚本已在隔离环境复跑，全部一致。\n\n{table}{tail}')


def review():
    """维护者裁决，只在有争议时需要：/accept 标签1, 标签2 （指定确认哪些） 或 /reject（作废这份提交）。"""
    it = issue()
    line = os.environ.get('COMMENT', '').splitlines()[0].strip() if os.environ.get('COMMENT') else ''
    subs = load('submissions.json', [])
    s = next((x for x in subs if x['issue'] == it['number']), None)
    if not s:
        return say('没有找到这个 issue 对应的提交。')
    if line.startswith('/reject'):
        s['override'] = 'reject'
    else:
        s['override'] = [l.strip() for l in line[len('/accept'):].split(',') if l.strip()]
    s['reviewed_at'] = now()
    save('submissions.json', subs)
    subs, _ = refresh()
    s = next(x for x in subs if x['issue'] == it['number'])
    say(f'维护者已裁决 `{s["paper"]}`：' + ('作废，不计分。' if s['status'] == 'rejected' else
        f'记 {s["points"]} 分。' + (f'计分的问题：{"、".join(c["label"] for c in s["confirmed"])}（待 Lean 核实）。' if s['confirmed'] else '')))


def release_formalised(claims, lean):
    """领取人在领取之后已经交了这篇的形式化：释放领取，不再占名额（论文已归他，别人也领不走）。
    原地改 claims，返回释放的论文。"""
    forms = [(f.get('paper'), (f.get('user') or '').lower(), f.get('at') or '') for f in (lean.get('forms') or {}).values()]
    gone = [k for k, v in claims.items() if v.get('status') == 'claimed'
            and any(p == k and u == (v.get('user') or '').lower() and at >= v.get('at', '') for p, u, at in forms)]
    for k in gone:
        del claims[k]
    return gone


def correct_pending_note():
    """#10481 的推荐误指未排版的草稿。只同步已在原 issue 更正的文字，已裁决或另有修改则跳过。"""
    old = '请审 v2 的 thm:int_manifold。按文中完备无边界子流形的维数、体积、截面曲率与单射半径限制定义候选类。核实独立样本量达到含 U_int 和四次对数的指定阈值时，经验风险极小化解的总体风险与该类最优下确界之差小于 ε 的概率大于 1−δ。'
    props = load('proposals.json', [])
    for p in props:
        if (p.get('issue') == 10481 and p.get('id') == '1310.0425' and p.get('user') == 'lizaixi01'
                and p.get('status') == 'pending' and p.get('note') == old):
            p['note'] = '更正原推荐。请审 [v2 第 7 页定理 1](https://arxiv.org/pdf/1310.0425v2#page=7)（thm:ext_manifold）。在论文规定的 G(d,V,τ) 类和样本量下，若流形的经验风险比同类下确界高不到 ε/2，核对其总体风险比同类下确界高不到 ε 的概率是否大于 1−δ。原推荐误引了未排入正文的 thm:int_manifold，请忽略该段。'
            save('proposals.json', props)
            return


def expire():
    correct_pending_note()
    claims = load('claims.json', {})
    t = time.time()
    gone = [k for k, v in claims.items() if v['status'] == 'claimed'
            and t - datetime.strptime(v['at'], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc).timestamp() > LEASE_HOURS * 3600]
    for k in gone:
        del claims[k]
    gone += release_formalised(claims, load('lean.json', {}))  # 兜底：交了形式化但当时没释放的
    save('claims.json', claims)
    sync_counts(load('tasks.json', []))   # 方向表改过时，旧编号的论文改归新方向，directions.json 跟着重写
    import lean_desk
    if os.path.exists(os.path.join(DATA, lean_desk.DUTIES)):   # 过期、已经交了的复核收回，再派给别人
        save(lean_desk.DUTIES, lean_desk.load_duties(lean_desk.state()))
    try:  # 顺手给新推荐、还没取到引用数的论文补上（取不到就下次再试）
        import citations
        citations.main()
    except Exception as e:  # noqa: BLE001
        print('补引用数失败：', e)
    refresh()  # 过期的交叉复核领取会重新开放；赏金倍数随引用数更新
    import lean_desk  # Lean 分随规则和引用数变化，每小时全量重算一次；顺带自动复活存量旧账（有上限不死循环）
    st = lean_desk.state()
    revived = lean_desk.revive_stale(st)
    if revived:
        lean_desk.save_state(st)
        print('revived', revived)
    lean_desk.sync(st)
    print('released', gone)
    retry_arxiv()
    retry_dois()


STOPPED = ('Python 审计提交已于 2026-12-10 停收，审计台只收 Lean（和哥德巴赫台、DeepMind 一样）。\n\n'
           '请改用 Lean 流程：开标题为 `formalise <arXiv 编号>` 的 issue，交论文结论的 Lean 形式化。'
           '提示词：https://lizaixi01.github.io/paper-audit-desk/prompt/lean-zh.md ，'
           '规则：https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md\n\n'
           '停收前的提交保留为历史记录，不再计分；停收前的贡献者都获得了「审计先驱者」荣誉徽章。')


def stopped():
    say(STOPPED)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'stopped':
        stopped()
        sys.exit(0)
    {'claim': claim, 'add': add, 'review': review, 'expire': expire, 'refresh': refresh}.get(cmd, lambda: None)()
    if cmd == 'rerun':
        rerun(sys.argv[2])
    elif cmd == 'record':
        record(sys.argv[2])
