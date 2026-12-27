"""使用合成示例检查凭据的边界和失败行为。"""

import hashlib
import json
import unittest
from copy import deepcopy

from pair_receipt import candidate_forms, encode, lookup


CHECKLIST = ('quantifiers', 'bounds', 'hypotheses', 'conventions', 'definitions',
             'satisfiable', 'junk_values', 'as_printed')
PROVIDER = 'local-review'
MODEL = 'example-model'


def h(s):
    return hashlib.sha256(s.encode()).hexdigest()


def make_request():
    return dict(form='A40', paper='sample', version='v2', source_sha256=h('source excerpt'),
                prompt_sha256=h('complete prompt'), provider=PROVIDER, model=MODEL,
                claims={'claim_2': dict(key=h('version of both translations'),
                                         plain='示例的原提交说明', peer_plain='另一份提交的示例说明')})


def example():
    def entry(text):
        return dict(verdict='ok', readback=text, note='模拟稿件的第二小节，引理二。', label='Lemma 2',
                    checklist=dict.fromkeys(CHECKLIST, True))

    return dict(claims={'claim_2': entry('所有满足前提的自然数都满足这个等式。'),
                        'peer_claim_2': entry('第二版在同一范围逐一要求等式对自然数成立。')},
                coverage={'results': ['Lemma 2'], 'main': 'Lemma 2'})


def batch(*records):
    return json.dumps(records, ensure_ascii=False, separators=(",", ":"))


def digest(request, reply):
    """不经过 encode 做字段校验，模拟自行重算摘要的提交者。"""
    payload = json.dumps(
        {"request": request, "reply": reply}, ensure_ascii=False,
        sort_keys=True, separators=(",", ":"),
    )
    return hashlib.sha256(payload.encode()).hexdigest()


def two_pairs():
    request, reply = make_request(), example()
    request["claims"]["claim_7"] = {
        "plain": "另一段合成原稿", "peer_plain": "另一段合成第二稿",
        "key": h("seven"), "location": {"lines": [30, 31]},
    }
    for prefix in ("", "peer_"):
        entry = deepcopy(reply["claims"][prefix + "claim_2"])
        entry["readback"] += "这是第七项。"
        reply["claims"][prefix + "claim_7"] = entry
    return request, reply


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.request = make_request()
        self.reply = example()
        self.record = encode(self.request, self.reply)
        self.raw = batch(self.record)

    def assertInvalidBatch(self, raw):
        self.assertEqual(candidate_forms(raw), set())
        self.assertIsNone(lookup(self.request, raw))

    def test_29_pairs_without_peer_descriptions(self):
        request = dict(self.request, form="A1", claims={})
        reply = {"claims": {}}
        for i in range(1, 30):
            name = f"claim_{i}"
            request["claims"][name] = {
                "key": h(name), "plain": f"第 {i} 项的首稿说明", "peer_plain": "",
            }
            for prefix in ("", "peer_"):
                item = deepcopy(self.reply["claims"][prefix + "claim_2"])
                item["readback"] = f"第 {i} 项。" + item["readback"]
                reply["claims"][prefix + name] = item
        raw = batch(encode(request, reply))
        self.assertEqual(candidate_forms(raw), {"A1"})
        self.assertEqual(lookup(request, raw), reply)
        del reply["claims"]["peer_claim_29"]
        with self.assertRaises(ValueError):
            encode(request, reply)

    def test_blank_peer_description_is_bound_verbatim(self):
        previous = self.raw
        for value in ("", " ", "\t\n ", "\u3000"):
            with self.subTest(value=value):
                pair = self.request["claims"]["claim_2"]
                pair["peer_plain"] = value
                record = encode(self.request, self.reply)
                self.assertEqual(pair["peer_plain"], value)
                self.assertEqual(record["key"], digest(self.request, record["reply"]))
                self.assertIsNone(lookup(self.request, previous))
                previous = batch(record)
                self.assertEqual(lookup(self.request, previous), record["reply"])

    def test_minimal_record_and_ignored_coverage(self):
        self.request["extra"] = {"prompt": ["不应存储的提示词"]}
        self.reply["coverage"] = {"score": 0, "passed": False, "origin": "忽略此信息"}
        record = encode(self.request, self.reply)
        expected = {"claims": self.reply["claims"]}
        self.assertEqual(record, {
            "kind": "pair_review", "form": "A40", "provider": PROVIDER,
            "model": MODEL, "key": record["key"], "reply": expected,
        })
        self.assertRegex(record["key"], r"^[0-9a-f]{64}$")
        raw = batch(record)
        for secret in (*self.request["claims"]["claim_2"].values(),
                       self.request["source_sha256"], self.request["prompt_sha256"],
                       "不应存储的提示词", "忽略此信息"):
            self.assertNotIn(secret, raw)
        self.assertEqual(record, encode(self.request, expected))
        self.assertEqual(lookup(self.request, raw), expected)

    def test_canonical_digest_binds_complete_request_and_clean_reply(self):
        request, reply = two_pairs()
        request["extra"] = [{"second": 2, "first": [True, None, 1.5]}]
        record = encode(request, reply)
        self.assertEqual(record["key"], digest(request, {"claims": reply["claims"]}))

        def reorder(obj):
            return json.loads(json.dumps(obj), object_pairs_hook=lambda p: dict(reversed(p)))

        self.assertEqual(record, encode(reorder(request), reorder(reply)))
        self.assertEqual(lookup(reorder(request), batch(reorder(record))), record["reply"])

    def test_no_shared_mutable_data(self):
        first, second = self.reply["claims"].values()
        second["checklist"] = first["checklist"]
        before = deepcopy((self.request, self.reply))
        record = encode(self.request, self.reply)
        self.assertEqual(before, (self.request, self.reply))
        first["checklist"].clear()
        second["note"] = "已变动"
        self.assertEqual(record, self.record)
        record["reply"]["claims"]["claim_2"]["checklist"].clear()
        self.assertTrue(record["reply"]["claims"]["peer_claim_2"]["checklist"])
        result = lookup(self.request, self.raw)
        result["claims"]["claim_2"]["checklist"].clear()
        self.assertEqual(lookup(self.request, self.raw), self.record["reply"])

    def test_problem_preserved_on_either_side(self):
        for name in ("claim_2", "peer_claim_2"):
            for flag in (False, True):
                with self.subTest(name=name, flag=flag):
                    reply = example()
                    item = reply["claims"][name]
                    del item["label"]
                    item.update(verdict="problem", note="遗漏了取值范围。")
                    item["checklist"]["bounds"] = flag
                    record = encode(self.request, reply)
                    self.assertEqual(lookup(self.request, batch(record)), {"claims": reply["claims"]})

    def test_stale_request_including_each_translation(self):
        request, reply = two_pairs()
        record = encode(request, reply)
        pair = ("claims", "claim_7")
        for path, value in [
            (("form",), "A41"), (("model",), "new"), (("provider",), "other"),
            (("paper",), "changed"), (("version",), "v3"),
            (("prompt_sha256",), h("prompt")),
            (("source_sha256",), h("source")),
            (pair + ("plain",), "改动原稿"), (pair + ("peer_plain",), "改动第二稿"),
            (pair + ("key",), h("author or revision changed")),
            (pair + ("location", "lines", 1), 32), (("extra",), {"nested": ["new"]}),
        ]:
            with self.subTest(path=path):
                changed = deepcopy(request)
                parent = changed
                for part in path[:-1]:
                    parent = parent[part]
                parent[path[-1]] = value
                self.assertNotEqual(encode(changed, reply)["key"], record["key"])
                self.assertIsNone(lookup(changed, batch(record)))
        self.assertIsNone(lookup(request, self.raw))
        self.assertIsNone(lookup(self.request, batch(record)))

    def test_missing_or_malformed_request(self):
        cases = [None, [], {}, dict(self.request, claims={})]
        for field in self.request:
            missing = make_request()
            del missing[field]
            cases.append(missing)
        for field, value in [
            ("form", "A４０"), ("form", "A40\n"), ("form", "A40/1"),
            ("provider", []), ("model", " "), ("paper", True), ("version", 2),
            ("source_sha256", "0" * 63), ("prompt_sha256", "g" * 64), ("claims", [1]),
        ]:
            cases.append(dict(self.request, **{field: value}))
        for wrong in ("peer_claim_2", "claim_", "claim_-2", "claim_二"):
            cases.append(dict(self.request, claims={wrong: self.request["claims"]["claim_2"]}))
        for field, value in (
            ("key", "abc"), ("plain", ""), ("plain", " \t\n"), ("peer_plain", False),
            ("peer_plain", None), ("peer_plain", 0), ("peer_plain", []),
        ):
            for missing in (True, False):
                request = make_request()
                pair = request["claims"]["claim_2"]
                if missing:
                    del pair[field]
                else:
                    pair[field] = value
                cases.append(request)
        for i, request in enumerate(cases):
            with self.subTest(case=i):
                with self.assertRaises(ValueError):
                    encode(request, self.reply)
                self.assertIsNone(lookup(request, self.raw))

    def test_invalid_form_prefix_or_number(self):
        for form in ("B40", "a40", "AA40", "40", "A", "A0", "A01", "A-1",
                     "A+1", " A1", "A1\n", "A1０", "A１"):
            with self.subTest(form=form):
                request = dict(self.request, form=form)
                with self.assertRaises(ValueError):
                    encode(request, self.reply)
                bad = dict(self.record, form=form, key=digest(request, self.record["reply"]))
                self.assertIsNone(lookup(request, batch(bad)))
                self.assertInvalidBatch(batch(self.record, bad))

    def test_invalid_claim_names_even_with_matching_pairs(self):
        for name in ("Claim_1", "xclaim_1", "claim_", "claim_0", "claim_01",
                     "claim_-1", "claim_+1", "claim_1\n", "claim_1０", "claim_１"):
            with self.subTest(name=name):
                request = dict(self.request, form="A41", claims={
                    name: self.request["claims"]["claim_2"],
                })
                reply = {"claims": {
                    name: self.reply["claims"]["claim_2"],
                    "peer_" + name: self.reply["claims"]["peer_claim_2"],
                }}
                with self.assertRaises(ValueError):
                    encode(request, reply)
                bad = dict(self.record, form="A41", reply=reply, key=digest(request, reply))
                self.assertIsNone(lookup(request, batch(bad)))
                self.assertInvalidBatch(batch(bad, self.record))

    def test_every_pair_must_match_request(self):
        request, reply = two_pairs()
        for name in reply["claims"]:
            incomplete = deepcopy(reply)
            del incomplete["claims"][name]
            with self.subTest(name=name), self.assertRaises(ValueError):
                encode(request, incomplete)
        with self.assertRaises(ValueError):
            encode(request, self.reply)
        with self.assertRaises(ValueError):
            encode(self.request, reply)
        for wrong in (None, [], {}, {"claims": {}}, {"claims": [1]},
                      dict(self.reply, score=1), dict(self.reply, passed=True)):
            with self.assertRaises(ValueError):
                encode(self.request, wrong)
        for wrong in ("peer_claim_02", "verdict", "claim_2_extra"):
            changed = example()
            changed["claims"][wrong] = changed["claims"]["claim_2"]
            with self.assertRaises(ValueError):
                encode(self.request, changed)

    def test_required_fields_and_types_on_each_side(self):
        for name in self.reply["claims"]:
            for field in ("verdict", "checklist", "readback", "note"):
                reply = example()
                del reply["claims"][name][field]
                with self.subTest(name=name, missing=field), self.assertRaises(ValueError):
                    encode(self.request, reply)
            for field, value in [
                ("verdict", "OK"), ("verdict", []), ("verdict", True),
                ("checklist", [True] * 8), ("note", 42), ("readback", {}),
                ("label", None), ("label", ["Lemma"]), ("source", "local"),
                ("score", 0), ("pass", True), ("coverage", {}), ("decision", "ok"),
            ]:
                reply = example()
                reply["claims"][name][field] = value
                with self.subTest(name=name, field=field), self.assertRaises(ValueError):
                    encode(self.request, reply)

    def test_checklist_exact_keys_strict_bools_and_ok_requires_all_true(self):
        checks = self.reply["claims"]["claim_2"]["checklist"]
        for field in CHECKLIST:
            missing = checks.copy()
            del missing[field]
            cases = [missing, dict(checks, score=True)]
            cases.extend(dict(checks, **{field: v}) for v in [False, 1, 0, "true", None, []])
            for i, case in enumerate(cases):
                reply = example()
                reply["claims"]["peer_claim_2"]["checklist"] = case
                with self.subTest(field=field, case=i), self.assertRaises(ValueError):
                    encode(self.request, reply)

    def test_each_readback_checked_against_both_descriptions(self):
        for name in ("claim_2", "peer_claim_2"):
            for field, peer in (("plain", ""), ("plain", " \t"), ("plain", "另一稿"),
                                ("peer_plain", "Example_One、原文")):
                with self.subTest(name=name, field=field, peer=peer):
                    request = make_request()
                    pair = request["claims"]["claim_2"]
                    pair["peer_plain"] = peer
                    pair[field] = "Example_One、原文"
                    reply = deepcopy(self.record["reply"])
                    reply["claims"][name]["readback"] = " E X A M P L E-one 。原 文！"
                    with self.assertRaises(ValueError):
                        encode(request, reply)
                    raw = batch(dict(self.record, reply=reply, key=digest(request, reply)))
                    self.assertEqual(candidate_forms(raw), {"A40"})
                    self.assertIsNone(lookup(request, raw))

    def test_both_readbacks_can_be_identical(self):
        claims = self.reply["claims"]
        claims["peer_claim_2"] = deepcopy(claims["claim_2"])
        pair = self.request["claims"]["claim_2"]
        for peer in ("", pair["plain"], pair["peer_plain"]):
            with self.subTest(peer=peer):
                pair["peer_plain"] = peer
                raw = batch(encode(self.request, self.reply))
                result = lookup(self.request, raw)
                self.assertEqual(result, {"claims": claims})
                first, second = result["claims"]["claim_2"], result["claims"]["peer_claim_2"]
                self.assertIsNot(first["checklist"], second["checklist"])

    def test_text_boundaries_and_problem_explanation(self):
        item = self.reply["claims"]["claim_2"]
        item.update(verdict="problem", note="错" * 1000)
        for size in (10, 1000):
            item["readback"] = "字" * size
            record = encode(self.request, self.reply)
            self.assertEqual(lookup(self.request, batch(record))["claims"]["claim_2"], item)
        for field, value in [
            ("readback", "字" * 9), ("readback", " " * 11), ("readback", "字" * 1000 + " "),
            ("note", ""), ("note", "\t\n "), ("note", "..."), ("note", "错" * 1001),
        ]:
            reply = deepcopy(self.reply)
            reply["claims"]["claim_2"][field] = value
            with self.subTest(field=field, length=len(value)), self.assertRaises(ValueError):
                encode(self.request, reply)

    def test_invalid_json_data_including_discarded_inputs(self):
        cycle = []
        cycle.append({"back": cycle})
        deep = []
        for _ in range(1500):
            deep = [deep]
        for value in [cycle, deep, {1: "x"}, ("tuple",), b"bytes", object(),
                      float("inf"), float("nan"), "\ud800", {"\udfff": 1}, "\x00"]:
            with self.assertRaises(ValueError):
                encode(self.request, dict(self.reply, coverage=value))
            with self.assertRaises(ValueError):
                encode(dict(self.request, extra=value), self.reply)
        self.reply["claims"]["claim_2"]["note"] = "不合法\ud800"
        with self.assertRaises(ValueError):
            encode(self.request, self.reply)

    def test_errors_do_not_echo_inputs(self):
        secret = "绝不能回显的测试内容"
        for bad in (dict(self.reply, **{secret: True}), {"claims": {secret: {}}}):
            with self.assertRaises(ValueError) as error:
                encode(self.request, bad)
            self.assertNotIn(secret, str(error.exception))
        self.request["claims"]["claim_2"]["peer_plain"] = secret
        self.reply["claims"]["peer_claim_2"]["readback"] = secret + "！"
        with self.assertRaises(ValueError) as error:
            encode(self.request, self.reply)
        self.assertNotIn(secret, str(error.exception))

    def test_untrusted_batch_input(self):
        for raw in [
            None, True, {}, [self.record], self.raw.encode(), "", "null", "{}", "[]",
            json.dumps(self.record), "[0]", "[null]", "[[]]", self.raw + "[]", self.raw[:-1],
            "[NaN]", "[Infinity]", "[-Infinity]", "[1e999]", "[" * 1500 + "]" * 1500,
            self.raw + "\ud800", self.raw.replace("Lemma", r"\ud800"),
            "\ufeff" + self.raw, "unexpected" + self.raw,
        ]:
            self.assertInvalidBatch(raw)

    def test_duplicate_json_keys_even_if_last_value_is_correct(self):
        for token, duplicate in [
            ('"form":', r'"f\u006frm":"A41",'), ('"key":', '"key":"bad",'),
            ('"reply":', '"reply":null,'), ('"claims":', '"claims":{},'),
            ('"claim_2":', '"claim_2":false,'), ('"verdict":', '"verdict":"problem",'),
            ('"quantifiers":', '"quantifiers":false,'),
        ]:
            with self.subTest(token=token):
                bad = self.raw.replace(token, duplicate + token, 1)
                self.assertNotEqual(bad, self.raw)
                self.assertEqual(json.loads(bad), [self.record])
                self.assertInvalidBatch(bad)

    def test_record_fields_are_exact_and_cannot_override_request(self):
        for field in self.record:
            bad = self.record.copy()
            del bad[field]
            with self.subTest(missing=field):
                self.assertInvalidBatch(batch(bad))
        for field, value in [
            ("kind", "other"), ("form", "A41"), ("model", "another-model"),
            ("provider", "another-provider"), ("key", "0" * 64), ("key", []),
            ("reply", self.reply), ("source", "extra"), ("approved", True),
        ]:
            with self.subTest(field=field):
                bad = dict(self.record, **{field: value})
                self.assertIsNone(lookup(self.request, batch(bad)))
        for field in ("form", "provider", "model"):
            different = dict(self.request, **{field: "A41"})
            bad = encode(different, self.reply)
            bad[field] = self.request[field]
            self.assertIsNone(lookup(self.request, batch(bad)))

    def test_even_valid_nested_edits_invalidate_digest(self):
        item = self.reply["claims"]["peer_claim_2"]
        item.update(verdict="problem", note="少写了量词。")
        record = encode(self.request, self.reply)
        for field, value in [
            ("verdict", "ok"), ("note", "说明已改变"), ("label", "Lemma 3"),
            ("readback", item["readback"] + "再加一句。"),
            ("checklist", dict(item["checklist"], quantifiers=False)),
        ]:
            changed = deepcopy(record)
            changed["reply"]["claims"]["peer_claim_2"][field] = value
            with self.subTest(field=field):
                new = encode(self.request, changed["reply"])
                self.assertNotEqual(new["key"], record["key"])
                self.assertIsNone(lookup(self.request, batch(changed)))

    def test_recomputed_digest_cannot_replace_validation(self):
        def rejected(request, reply):
            row = dict(self.record, reply=reply, key=digest(request, reply))
            self.assertIsNone(lookup(request, batch(row)))

        request, _ = two_pairs()
        rejected(request, self.record["reply"])  # 少了一整对
        missing = deepcopy(self.record["reply"])
        del missing["claims"]["peer_claim_2"]
        rejected(self.request, missing)
        for edit in [
            {"checklist": dict.fromkeys(CHECKLIST, 1)},
            {"checklist": dict.fromkeys(CHECKLIST, False)},
            {"verdict": "problem", "note": " "}, {"approved": True},
            {"readback": "另 一 份 提 交 的 示 例 说 明！"},
        ]:
            reply = deepcopy(self.record["reply"])
            reply["claims"]["peer_claim_2"].update(edit)
            rejected(self.request, reply)

    def test_candidates_are_only_structural_hints(self):
        self.reply["claims"]["claim_2"].update(verdict="problem", note="取值范围有误。")
        problem = encode(self.request, self.reply)
        self.assertEqual(candidate_forms(batch(problem)), {"A40"})
        self.assertEqual(lookup(self.request, batch(problem)), problem["reply"])
        for row in (dict(problem, key="0" * 64), dict(problem, provider="another"),
                    encode(dict(self.request, version="v1"), self.reply)):
            raw = batch(row)
            self.assertEqual(candidate_forms(raw), {"A40"})
            self.assertIsNone(lookup(self.request, raw))

    def test_other_forms_and_duplicate_forms(self):
        request, reply = two_pairs()
        request.update(form="A41", provider="other", model="another")
        other = encode(request, reply)
        for rows in [(self.record, other), (other, self.record)]:
            self.assertEqual(candidate_forms(batch(*rows)), {"A40", "A41"})
            self.assertEqual(lookup(self.request, batch(*rows)), self.record["reply"])
            self.assertEqual(lookup(request, batch(*rows)), other["reply"])
        self.assertIsNone(lookup(self.request, batch(other)))
        stale = encode(dict(self.request, version="v1"), self.reply)
        for rows in [(self.record, self.record), (stale, self.record),
                     (self.record, stale), (other, self.record, other)]:
            self.assertInvalidBatch(batch(*rows))

    def test_malformed_other_row_rejects_whole_batch_in_either_order(self):
        other = encode(dict(self.request, form="A41"), self.reply)
        bad_rows = [
            None, [], {}, dict(other, form=[]), dict(other, model=None),
            dict(other, key="bad"), dict(other, reply={}), dict(other, approved=True),
            dict(other, reply=self.reply), dict(other, provider="bad\x00"),
        ]
        for edit in ({"verdict": 1}, {"source": "extra"}, {"note": 0},
                     {"checklist": dict.fromkeys(CHECKLIST, 1)}):
            bad = deepcopy(other)
            bad["reply"]["claims"]["claim_2"].update(edit)
            bad_rows.append(bad)
        missing = deepcopy(other)
        del missing["reply"]["claims"]["peer_claim_2"]
        bad_rows.append(missing)
        for i, bad in enumerate(bad_rows):
            with self.subTest(case=i):
                self.assertInvalidBatch(batch(self.record, bad))
                self.assertInvalidBatch(batch(bad, self.record))

    def test_utf8_limit_counts_the_entire_input_including_whitespace(self):
        rows = [encode(dict(self.request, form="A" + str(i)), self.reply)
                for i in range(40, 60)]
        raw = batch(*rows)
        limit = raw + " " * (47000 - len(raw.encode("utf-8")))
        self.assertEqual(len(limit.encode("utf-8")), 47000)
        self.assertLess(len(limit + " "), 47000)
        self.assertEqual(candidate_forms(limit), {row["form"] for row in rows})
        for row in rows:
            request = dict(self.request, form=row["form"])
            self.assertEqual(lookup(request, limit), row["reply"])
        self.assertInvalidBatch(limit + " ")
        self.assertInvalidBatch(" " * 47001 + self.raw)


if __name__ == "__main__":
    unittest.main()
