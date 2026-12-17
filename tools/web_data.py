"""给网页用的瘦身数据：从 data/lean.json 派生三份文件（另有一份公告栏的），lean.json 原样保留（desk.py、ci.py 直接读它）。

- lean_index.json：论文页列表要的最小数据（约 40KB 压缩后）：每份形式化的编号、论文、提交者、版本、issue，
  每条命题的状态，以及后端算好的「Lean 确认」进展（view，见 claim_view，判定用 ci.py 同一套函数）。
  页面先用它把列表、筛选、KPI、状态标签都显示出来。
- lean_detail.json：展开、搜索时才用的文字：命题标题（label）、白话说明（plain）、跳过的结论（skipped）。
  约 2MB，论文页等列表出来后在后台取。
- lean_list.json：看板（审计台 AI 待办、提交节奏）要的全部状态字段，删掉网页不读的长文本和上面的展示文字。
- bulletin.json：公告栏弹窗要的那点数据（十几 KB），从 tasks、lean_credits、findings、activity、overview 里
  只挑用得上的行和字段，形状不变；怎么算仍在 web/src/lib/bulletin.ts。发布时也写进每个页面（tools/inline_data.py），点开不用等。

  python3 tools/web_data.py <输出目录>   # 写上面四份（发布 gh-pages 时用）
  python3 tools/web_data.py - index       # lean_index 写到标准输出（本地 vite dev/preview 用；detail、list、bulletin 同理）

删掉的都是网页从来不显示、也不参与判定的长文本。前端要用其中某个字段时，先从 DROP 里拿掉。
"""
import json
import sys
from datetime import date, timedelta
from pathlib import Path

import ci

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / 'data' / 'lean.json'
NAMES = {'index': 'lean_index.json', 'detail': 'lean_detail.json', 'list': 'lean_list.json', 'bulletin': 'bulletin.json'}

# 命题顶层：论文原文摘录、给重写第二版的提示，网页不显示。
DROP_CLAIM = {'original', 'second_hint'}
# 命题里各条记录（reviews、judge、result、differ、ai_equiv 等）的长文本：
# 审核意见、复述、逐条判词、重算脚本、Agent 自报信息、报错、定性理由。
DROP = {'note', 'readback', 'verdicts', 'recompute', 'agent', 'errors', 'reasons', 'two_level'}
# 拆到 lean_detail.json 的展示文字：命题的白话说明、整份形式化的跳过理由（标题 label 在 lean_list 里也留着，看板要用）。
TEXT_CLAIM = 'plain'
TEXT_FORM = 'skipped'
# 网页只判断有没有附件，不看内容。
PRESENCE = {'attached'}


def _record(value):
    if isinstance(value, dict):
        return {k: v for k, v in value.items() if k not in DROP}
    if isinstance(value, list):
        return [_record(v) for v in value]
    return value


def slim_claim(claim: dict) -> dict:
    out = {}
    for key, value in claim.items():
        if key in DROP_CLAIM or key == TEXT_CLAIM:
            continue
        if key in PRESENCE:
            if value is not None:
                out[key] = True
            continue
        out[key] = _record(value)
    return out


def slim_lean(lean: dict) -> dict:
    """lean_list：forms 去掉跳过理由（其余字段原样，coverage 看板要用），claims 逐条瘦身。"""
    return {
        'forms': {k: {a: b for a, b in f.items() if a != TEXT_FORM} for k, f in lean.get('forms', {}).items()},
        'claims': {k: slim_claim(c) for k, c in lean.get('claims', {}).items()},
        # 物理/工程论文的建模假设：页面说「Lean 确认」时要标「物理模型未核」（AUDIT_STANDARD 第 1 节），很小，原样保留
        **({'models': lean['models']} if lean.get('models') else {}),
    }


def claim_view(c: dict, claims: dict) -> str | None:
    """这条命题在「Lean 确认」上走到哪一步的代码；还不是 Lean 确认（证伪 + 独立第二版等价）时返回 None，页面按 status 显示。
    规则只在 tools/ci.py claim_view（取它的 step，取值见那里），这里不另写一份。每次发布现算，不依赖 lean.json 里存的 view。"""
    return ci.claim_view(c, claims)['step'] or None


FORM_INDEX = ('paper', 'user', 'version', 'issue', 'all_skipped')


def lean_index(lean: dict) -> dict:
    """lean_index：{forms: {形式化编号: {paper, user, version, issue, all_skipped?, claims: [...]}}}。
    claims 里每条是 [编号后缀, status] 或 [编号后缀, status, view]（view == 'corrected' 时再加改正的版本），
    命题编号 = 形式化编号 + '.' + 后缀，按 lean.json 里的顺序。页面（web/src/lib/lean.ts leanFromIndex）还原成 lean.json 的形状。"""
    claims = lean.get('claims', {})
    rows: dict[str, list] = {}
    for k, c in claims.items():
        form, _, suffix = k.rpartition('.')
        if form != c.get('form'):
            raise ValueError(f'命题编号 {k} 不是 {c.get("form")}.<后缀>')
        row = [suffix, c.get('status')]
        view = claim_view(c, claims)
        if view:
            row.append(view)
            if view == 'corrected':
                row.append(c['judge']['version']['corrected_in'])
        rows.setdefault(form, []).append(row)
    forms = {}
    for k, f in lean.get('forms', {}).items():
        out = {a: f[a] for a in FORM_INDEX if f.get(a) not in (None, '', False)}
        out['claims'] = rows.get(k, [])
        forms[k] = out
    return {'forms': forms}


def lean_detail(lean: dict) -> dict:
    """lean_detail：命题的标题和白话说明、形式化的跳过的结论；只收有内容的条目，键和 lean.json 一致。"""
    claims = {}
    for k, c in lean.get('claims', {}).items():
        row = {a: c[a] for a in ('label', TEXT_CLAIM) if c.get(a)}
        if row:
            claims[k] = row
    return {
        'forms': {k: f[TEXT_FORM] for k, f in lean.get('forms', {}).items() if f.get(TEXT_FORM)},
        'claims': claims,
    }


BULLETIN_FROM = ('overview', 'tasks', 'lean_credits', 'findings', 'activity')
BULLETIN_DAYS = 21   # 得分王只看本周和上周（北京时间，周一起），多留几天余量


def _pick(row: dict, keys: tuple) -> dict:
    return {k: row[k] for k in keys if row.get(k) not in (None, '')}


def bulletin(data: Path) -> dict:
    """bulletin.json：公告栏要的行和字段。只做筛选，不算分、不判定。"""
    def load(name, empty):
        return json.loads((data / (name + '.json')).read_text(encoding='utf-8')) or empty

    overview = load('overview', {})
    tasks = load('tasks', [])
    credits = load('lean_credits', [])
    early = (overview.get('sections') or {}).get('early') or []
    problems = {str(f.get('paper')) for f in overview.get('found') or []} | {str(p) for p in early}
    tagged = {t.get('id') for t in tasks if str(t.get('spotlight') or '').strip()}
    scored = {str(c.get('paper')) for c in credits} & tagged
    activity = load('activity', {})
    users = activity.get('users') or {}
    latest = max((day for days in users.values() for day in days or {}), default='')
    since = (date.fromisoformat(latest) - timedelta(days=BULLETIN_DAYS)).isoformat() if latest else ''
    recent = {u: {d: v for d, v in (days or {}).items() if d >= since} for u, days in users.items()}
    return {
        'overview': {'found': overview.get('found') or [], 'sections': {'early': early}},
        'tasks': [_pick(t, ('id', 'title', 'spotlight', 'citations')) for t in tasks if t.get('id') in scored | problems],
        'lean_credits': [_pick(c, ('user', 'paper', 'kind', 'points', 'source', 'ref')) for c in credits
                         if str(c.get('paper')) in scored | problems],
        'findings': [_pick(f, ('paper', 'paper_title', 'sev', 'title', 'source', 'ref', 'at')) for f in load('findings', [])
                     if str(f.get('paper')) in problems],
        'activity': {**_pick(activity, ('updated',)), 'users': {u: days for u, days in recent.items() if days}},
    }


def bulletin_or_none(data: Path) -> dict | None:
    """公告栏只是展示：来源不齐就不生成（不拿半份充数），数据坏了只打警告，都不挡整站的数据同步。"""
    if not all((data / (n + '.json')).exists() for n in BULLETIN_FROM):
        return None
    try:
        return bulletin(data)
    except Exception as error:
        print(f'::warning::bulletin.json 没生成：{error!r}', file=sys.stderr)
        return None


def _dump(value) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'))


def render(source: Path | None = None) -> dict[str, str]:
    source = source or SOURCE
    lean = json.loads(source.read_text(encoding='utf-8'))
    out = {'index': _dump(lean_index(lean)), 'detail': _dump(lean_detail(lean)), 'list': _dump(slim_lean(lean))}
    board = bulletin_or_none(source.parent)
    if board is not None:
        out['bulletin'] = _dump(board)
    return out


def main(argv: list[str]) -> int:
    if argv[:1] == ['-'] and len(argv) == 2 and argv[1] in NAMES:
        text = render().get(argv[1])
        if text is None:
            return 1
        sys.stdout.write(text)
        return 0
    if len(argv) != 1 or argv[0] == '-':
        print(__doc__, file=sys.stderr)
        return 2
    for kind, text in render().items():
        out = Path(argv[0]) / NAMES[kind]
        tmp = out.with_suffix('.tmp')
        tmp.write_text(text, encoding='utf-8')
        tmp.replace(out)
        print(f'{out}: {len(text.encode()) // 1024} KB')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
