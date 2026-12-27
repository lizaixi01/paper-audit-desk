"""双稿复核凭据。摘要只用于发现变化，不能证明审核者身份或审核质量。"""

import hashlib
import json
import math
import re


_MAX_BYTES = 47000
_FORM = re.compile(r"A[1-9][0-9]*")
_CLAIM = re.compile(r"claim_[1-9][0-9]*")
_SHA256 = re.compile(r"[0-9a-f]{64}")
# 保留正文中常用的换行、回车和制表符。拒绝其他控制字符和孤立代理码点。
_ILLEGAL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\ud800-\udfff]")
_CHECKLIST = {
    "quantifiers", "bounds", "hypotheses", "conventions", "definitions",
    "satisfiable", "junk_values", "as_printed",
}
_ENTRY_FIELDS = {"verdict", "readback", "note", "checklist"}
_RECORD_FIELDS = {"kind", "form", "provider", "model", "key", "reply"}


def _check_json(root):
    """也检查请求扩展和将丢弃的 coverage，避免 JSON 编码器隐式改写类型。"""
    active = set()
    checked = set()

    def visit(value):
        kind = type(value)
        if kind is str:
            if _ILLEGAL.search(value):
                raise ValueError("文本中含有非法字符")
        elif kind is dict or kind is list:
            identity = id(value)
            if identity in active:
                raise ValueError("JSON 数据不能含有循环引用")
            if identity in checked:
                return
            active.add(identity)
            if kind is dict:
                for key in value:
                    if type(key) is not str:
                        raise ValueError("JSON 对象的键必须是字符串")
                    visit(key)
            children = value.values() if kind is dict else value
            for child in children:
                visit(child)
            active.remove(identity)
            checked.add(identity)
        elif kind is float:
            if not math.isfinite(value):
                raise ValueError("JSON 数字必须是有限值")
        elif value is not None and kind is not bool and kind is not int:
            raise ValueError("数据包含不支持的 JSON 类型")

    try:
        visit(root)
    except RecursionError:
        raise ValueError("JSON 数据嵌套过深") from None


def _text(obj, field):
    value = obj.get(field)
    if type(value) is not str or not value.strip():
        raise ValueError(f"{field} 必须是非空字符串")
    return value


def _check_identity(obj):
    if not _FORM.fullmatch(_text(obj, "form")):
        raise ValueError("form 必须是 A 后接无前导零的正整数")
    _text(obj, "provider")
    _text(obj, "model")


def _check_request(request):
    _check_json(request)
    if type(request) is not dict:
        raise ValueError("request 必须是对象")
    _check_identity(request)
    _text(request, "paper")
    _text(request, "version")
    for field in ("source_sha256", "prompt_sha256"):
        if not _SHA256.fullmatch(_text(request, field)):
            raise ValueError(f"{field} 必须是 64 位小写十六进制摘要")
    claims = request.get("claims")
    if type(claims) is not dict or not claims:
        raise ValueError("请求必须包含非空的 claims 对象")
    for name, pair in claims.items():
        if not _CLAIM.fullmatch(name):
            raise ValueError("声明名必须是 claim_ 后接无前导零的正整数")
        if type(pair) is not dict:
            raise ValueError("请求中的每对译文必须是对象")
        if not _SHA256.fullmatch(_text(pair, "key")):
            raise ValueError("每对译文的 key 必须是 64 位小写十六进制摘要")
        _text(pair, "plain")
        if type(pair.get("peer_plain")) is not str:
            raise ValueError("peer_plain 必须存在且为字符串，可以为空")


def _squash(text):
    return re.sub(r"[\s\W_]+", "", text).lower()


def _entry(item):
    if type(item) is not dict or item.keys() - {"label"} != _ENTRY_FIELDS:
        raise ValueError("每项复核都必须包含规定字段，只有 label 可选")
    verdict = item["verdict"]
    if verdict not in ("ok", "problem"):
        raise ValueError("verdict 必须是 ok 或 problem")
    checks = item["checklist"]
    if type(checks) is not dict or checks.keys() != _CHECKLIST:
        raise ValueError("checklist 必须恰好包含规定的八项")
    if any(type(flag) is not bool for flag in checks.values()):
        raise ValueError("清单值必须是布尔值")
    if verdict == "ok" and not all(checks.values()):
        raise ValueError("ok 要求所有清单项均为真")

    readback = _text(item, "readback")
    note = _text(item, "note")
    if len(readback) > 1000 or len(note) > 1000:
        raise ValueError("readback 和 note 各自最多 1000 个字符")
    if len(readback.strip()) < 10 or not _squash(readback):
        raise ValueError("readback 至少需要 10 个字符且应含有正文")
    if verdict == "problem" and not _squash(note):
        raise ValueError("problem 必须说明具体问题")
    if "label" in item:
        _text(item, "label")
    return dict(item, checklist=checks.copy())


def _paired_keys(names):
    return {key for name in names for key in (name, "peer_" + name)}


def _reply(reply):
    """只检查回复自身的成对结构和字段，不依赖原文。"""
    if type(reply) is not dict or reply.keys() - {"coverage"} != {"claims"}:
        raise ValueError("回复必须有 claims，另只允许可选的 coverage")
    claims = reply["claims"]
    if type(claims) is not dict or not claims:
        raise ValueError("回复的 claims 必须是非空对象")
    names = {name for name in claims if _CLAIM.fullmatch(name)}
    if claims.keys() != _paired_keys(names):
        raise ValueError("回复必须逐项配对，不能缺稿或增加其他判词")
    return {"claims": {key: _entry(item) for key, item in claims.items()}}


def _check_readbacks(originals, claims):
    if claims.keys() != _paired_keys(originals):
        raise ValueError("回复与请求的声明范围不一致")
    for name, pair in originals.items():
        # 两条读回可以相同，但各自都不能照抄本对任一提交者的说明。
        texts = (pair["plain"], pair["peer_plain"])
        descriptions = {_squash(text) for text in texts if text.strip()}
        for key in (name, "peer_" + name):
            if _squash(claims[key]["readback"]) in descriptions:
                raise ValueError("readback 不能照抄任一提交者的说明")


def _record(request, clean):
    _check_readbacks(request["claims"], clean["claims"])
    try:
        payload = json.dumps(
            {"request": request, "reply": clean}, sort_keys=True,
            ensure_ascii=False, separators=(",", ":"), allow_nan=False,
        ).encode("utf-8")
    except (TypeError, ValueError, OverflowError, RecursionError):
        raise ValueError("凭据输入无法按规范序列化") from None
    return {
        "kind": "pair_review", "form": request["form"],
        "provider": request["provider"], "model": request["model"],
        "key": hashlib.sha256(payload).hexdigest(), "reply": clean,
    }


def encode(request, reply):
    """校验并复制两稿复核结果。忽略 coverage，不存储也不计入摘要。"""
    _check_request(request)
    _check_json(reply)
    return _record(request, _reply(reply))


def _unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("JSON 中存在重复键")
    return obj


def _parse_batch(raw):
    """整批通过结构校验后才返回按表单编号索引的凭据。"""
    try:
        if type(raw) is not str or len(raw) > _MAX_BYTES:
            return {}
        if len(raw.encode("utf-8")) > _MAX_BYTES:
            return {}
        records = json.loads(raw, object_pairs_hook=_unique_object)
        if type(records) is not list:
            return {}
        _check_json(records)
        by_form = {}
        for row in records:
            if type(row) is not dict or row.keys() != _RECORD_FIELDS:
                return {}
            _check_identity(row)
            if row["kind"] != "pair_review" or row["form"] in by_form:
                return {}
            if not _SHA256.fullmatch(_text(row, "key")):
                return {}
            if _reply(row["reply"]) != row["reply"]:  # 凭据只允许规范化后的字段。
                return {}
            by_form[row["form"]] = row
        return by_form
    except (ValueError, OverflowError, RecursionError):
        return {}


def parse(text):
    """CLI 只接收单个 JSON 对象，可包在一层 json 围栏里，重复键直接拒绝。"""
    match = re.fullmatch(r"```(?:json)?\s*(.*?)\s*```", text.strip(), flags=re.I | re.S)
    value = json.loads(match.group(1) if match else text, object_pairs_hook=_unique_object)
    _check_json(value)
    if not isinstance(value, dict):
        raise ValueError("回复必须是一个 JSON 对象")
    return value


def candidate_forms(raw):
    """返回形如 A40 的候选编号集合。仅供预筛，不能据此采用回复。"""
    return set(_parse_batch(raw))


def lookup(request, raw):
    """用当前受信请求核对声明范围、两稿读回和摘要，失败时返回 None。"""
    records = _parse_batch(raw)
    if not records:
        return None
    try:
        _check_request(request)
        row = records.get(request["form"])
        if row is None or row != _record(request, row["reply"]):
            return None
        return row["reply"]
    except (ValueError, OverflowError, RecursionError):
        return None
