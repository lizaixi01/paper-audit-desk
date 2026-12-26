"""第二版复用的元数据检查。只读表，不读取 Lean，也不调用审计台。"""

import re
from collections import Counter, defaultdict
from collections.abc import Mapping
from itertools import combinations_with_replacement
from typing import NamedTuple, Optional

if __package__:
    from . import ci
else:
    import ci


_FIRST_ID = re.compile(r"(A[1-9][0-9]*)\.claim_([1-9][0-9]*)")
_DIGEST = re.compile(r"[0-9a-fA-F]{64}")
_MAX_ITEMS = 100
_FIRST_STATUSES = ("pending", "proved", "refuted", "frozen")
_INACTIVE = {
    "archived", "deleted", "draft", "failed", "inactive", "invalid",
    "rejected", "retired", "revoked", "stale", "superseded", "withdrawn",
}


def _text(value):
    return " ".join(value.split()) if isinstance(value, str) else ""


def label_key(label):
    """只折叠空白和编号前已知的类型词。保留编号后的完整断言。"""
    text = _text(label)
    # 要有明确的编号头，避免把表达式 EX + y 中的 EX 当作 Example 的缩写。
    head = re.match(r"^([^\W\d_]+)(\. ?| )(\d+(?:\.\d+)*)", text)
    if not head or head[1].lower() not in ci.KINDS:
        return text
    tail = text[head.end():]
    # 兼容 Theorem 2.7(i) 与 Theorem 2.7 (i)，保留正文里的括号和词界。
    if tail.startswith((" (", " （")):
        tail = tail[1:]
    return head[1].lower() + head[2].strip() + " " + head[3] + tail


def _same_value(a, b):
    # 论文号和版本可能是字符串或整数，不能把 True、1.0 当成整数 1。
    return type(a) is type(b) and a == b


def _valid_claim(claim, cid, fid, paper):
    return (isinstance(claim, Mapping) and claim.get("id") == cid
            and claim.get("form") == fid and _same_value(claim.get("paper"), paper)
            and bool(_text(claim.get("label")))
            and isinstance(claim.get("original", ""), str))


def _first(forms, cid, claim, ai_user):
    """校验第一版的表键、归属和命题状态，直接导出唯一合法的第二版 id。"""
    match = _FIRST_ID.fullmatch(cid) if isinstance(cid, str) else None
    if not match:
        return None
    fid, number = match.groups()
    form = forms.get(fid)
    if not isinstance(form, Mapping) or form.get("id") != fid:
        return None
    status = _text(form.get("status")).lower()
    if form.get("second_of") not in (None, "") or status == "second" or status in _INACTIVE:
        return None
    if not _text(form.get("user")) or form["user"] == ai_user:
        return None
    paper, version = form.get("paper"), form.get("version")
    if not paper or any(type(v) is not int and not _text(v) for v in (paper, version)):
        return None
    if not _valid_claim(claim, cid, fid, paper) or claim.get("status") not in _FIRST_STATUSES:
        return None
    if claim.get("user", form["user"]) != form["user"]:
        return None
    return (paper, version, label_key(claim["label"])), f"{fid}s{number}"


def _second(forms, claims, ai_user, first, sid, version):
    """只校验链路，保留标签不一致的记录供离线诊断。"""
    sf = forms.get(sid)
    if not isinstance(sf, Mapping) or sf.get("id") != sid or sf.get("user") != ai_user:
        return None
    if sf.get("second_of") != first["id"] or _text(sf.get("status")).lower() in _INACTIVE:
        return None
    if not _same_value(sf.get("paper"), first["paper"]) or not _same_value(sf.get("version"), version):
        return None
    scid = f"{sid}.claim_1"
    sc = claims.get(scid)
    if not _valid_claim(sc, scid, sid, first["paper"]) or sc.get("status") != "second":
        return None
    if sc.get("user", ai_user) != ai_user:
        return None
    return sf, sc


class _Record(NamedTuple):
    first: Mapping
    sf: Optional[Mapping]
    sc: Optional[Mapping]
    key: str
    location: str
    problem: str


def _records(s, ai_user, target=None, *, blind_equivalent=None):
    """一次遍历命题表。在线只收集目标所在的同名组，离线收集所有组。"""
    if not _text(ai_user) or not isinstance(s, Mapping):
        return
    forms, claims = s.get("forms"), s.get("claims")
    if not isinstance(forms, Mapping) or not isinstance(claims, Mapping):
        return
    wanted = None
    if target is not None:
        if not isinstance(target, Mapping):
            return
        cid = target.get("id")
        info = _first(forms, cid, target, ai_user)
        if not info or claims.get(cid) != target:
            return
        wanted, _ = info

    groups = defaultdict(list)
    for cid, claim in claims.items():
        if not isinstance(claim, Mapping):
            continue
        if target is not None and claim.get("paper") != target["paper"]:
            continue
        info = _first(forms, cid, claim, ai_user)
        if not info:
            continue
        scope, sid = info
        if wanted is None or scope == wanted:
            groups[scope].append((claim, sid))

    for (_, version, key), members in groups.items():
        counts = Counter(c["form"] for c, _ in members)
        locations = {_text(c.get("original")) for c, _ in members} - {""}
        ambiguous = len(locations) > 1 or any(n > 1 for n in counts.values())
        for first, sid in members:
            location = _text(first.get("original"))
            problem = ""
            if counts[first["form"]] > 1 or (ambiguous and not location):
                problem = "ambiguous_label"
            if target is not None and first["id"] == target["id"]:
                yield _Record(first, None, None, key, location, problem)
                continue
            linked = _second(forms, claims, ai_user, first, sid, version)
            if not linked:
                continue
            sf, sc = linked
            hint = _text(sc.get("original"))
            if label_key(sc["label"]) != key:
                problem = "second_label_mismatch"
            elif not problem and location and hint and location != hint:
                problem = "location_conflict"
                # 证明只消解第二版独立摘录的差异，不能消解重名或两个第一版的分歧。
                if (target is not None and version and not ambiguous
                        and first["form"] != target["form"]
                        and location == _text(target.get("original"))
                        and callable(blind_equivalent) and blind_equivalent(s, first) is True):
                    problem = ""
            yield _Record(first, sf, sc, key, location or hint, problem)


def _reason(left, right):
    """两条记录不宜互相复用的原因。空串表示元数据相容。"""
    if left.first["form"] == right.first["form"]:
        return "same_form"
    if left.key != right.key:
        return "label_mismatch"
    if left.location and right.location and left.location != right.location:
        return "location_conflict"
    return left.problem or right.problem


def _recency(candidate):
    """同类时间按原值排序，缺失时间排在最后。"""
    at = candidate[0].get("at")
    if isinstance(at, str) and at.strip():
        return 2, at
    if type(at) in (int, float):
        return 1, at
    return 0, 0


def matching_seconds(s, target, ai_user, *, blind_equivalent=None):
    """从新到旧产出 (第二版表单, 旧第一版命题, 第二版命题)，供筛选和统计。

    默认严格比对引文。仅在两个第一版的非空引文一致时可用严格等价证明
    消解第二版引文冲突。调用方仍需检查失败历史、重写条件和源码。
    """
    if target is None:
        return
    current = None
    others = []
    for record in _records(s, ai_user, target, blind_equivalent=blind_equivalent):
        if record.sf is None:
            current = record
        else:
            others.append(record)
    if current is None or current.problem:
        return

    candidates = []
    locations = set()
    for record in others:
        if _reason(current, record):
            continue
        if record.location:
            locations.add(record.location)
        candidates.append((record.sf, record.first, record.sc))
    # 新命题未填位置且仍有多个不同出处，不能靠时间猜测对应关系。
    if len(locations) > 1:
        return
    candidates.sort(key=_recency, reverse=True)
    yield from candidates


def _conflicts(group):
    """组内相同的比较只做一次，保留一对示例和它代表的无序命题对数。"""
    counts = Counter(r.first["form"] for r in group)
    buckets = defaultdict(list)
    for record in group:
        fid = record.first["form"]
        # 同稿有多个命题时保留稿号，避免合并后丢失 same_form 这一关系。
        sibling_form = fid if counts[fid] > 1 else None
        signature = (sibling_form, record.first["label"], record.location, record.problem)
        buckets[signature].append(record)

    for a, b in combinations_with_replacement(buckets.values(), 2):
        if a is b:
            if len(a) < 2:
                continue
            left, right = a[:2]
            count = len(a) * (len(a) - 1) // 2
        else:
            left, right = a[0], b[0]
            count = len(a) * len(b)
        reason = _reason(left, right)
        if reason and ci.same(left.first["label"], right.first["label"]):
            yield left.first["id"], right.first["id"], reason, count


def diagnose_reuse(s, ai_user, digests, limit=100):
    """按论文、版本及去包装源码的 SHA256 查找可疑复用，仅供人工复核。

    digests 以第二版表单 id 为键。仅比较第一版标签能被 ci.same 命中的记录。
    total 是可疑的无序命题对总数。重复冲突只列一个代表，最多列 100 项。
    去重或限量使示例少于总数时 truncated 为真。返回值不包含原文和摘要。
    """
    if not isinstance(digests, Mapping):
        return {"items": [], "total": 0, "truncated": False}
    limit = min(max(limit, 0), _MAX_ITEMS) if type(limit) is int else 0
    groups = defaultdict(list)
    for record in _records(s, ai_user):
        digest = digests.get(record.sf["id"])
        if isinstance(digest, str) and _DIGEST.fullmatch(digest):
            groups[record.sf["paper"], record.sf["version"], digest.lower()].append(record)

    items = []
    total = 0
    # 使用唯一的第一版命题 id 排序，避免混合类型的版本号参与排序。
    for group in groups.values():
        group.sort(key=lambda r: r.first["id"])
    for group in sorted(groups.values(), key=lambda g: g[0].first["id"]):
        for left, right, reason, count in _conflicts(group):
            total += count
            if len(items) < limit:
                items.append({"claim_ids": [left, right], "reason": reason})
    return {"items": items, "total": total, "truncated": total > len(items)}
