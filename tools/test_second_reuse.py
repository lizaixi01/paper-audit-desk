"""从仓库根目录运行 python3 -m unittest discover -s tools -p 'test_*.py'"""

import json
import unittest
from copy import deepcopy
from unittest.mock import Mock, call, patch

if __package__:
    from . import ai_desk, ci, second_reuse
else:
    # -I 启动时 Python 不会自动把脚本目录加入模块搜索路径。
    import os
    import sys
    if sys.flags.isolated:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import ai_desk
    import ci
    import second_reuse


UPPER = "Theorem 2.7 (upper bound)"
EQUALITY = "Theorem 2.7 (equality case)"


class LabelTests(unittest.TestCase):
    def test_legacy_hits_have_distinct_reuse_keys(self):
        for left, right in [
            (UPPER, EQUALITY),
            (UPPER, "Theorem 2.7 (lower bound)"),
            ("Lemma 3", "Lemma 3(i)"),
            ("Lemma 3(i)", "Lemma 3(i)-(iii)"),
            ("Lemma 3(i, ii)", "Lemma 3(ii)"),
            ("Lemma 3(1)", "Lemma 3(a)"),
            ("Proof of Theorem 2.7, step 1", "Theorem 2.7"),
            ("Theorem 2.7", "Theorems 2.7 and 2.8"),
            ("Lemma 3 and Proposition 4", "Lemma 3"),
            ("Theorem 2.7 (x + y)", "Theorem 2.7 (X + y)"),
            ("Theorem 2.7 (x + y)", "Theorem 2.7 (x - y)"),
            ("Theorem 2.7 f(x+y)", "Theorem 2.7 f(x)+y"),
            ("Theorem 2.7 (x y)", "Theorem 2.7 (xy)"),
            ("Lemma 3 (A)", "Lemma 3 (a)"),
            ("P(x)", "p(x)"),
            ("EX + y", "ex + y"),
        ]:
            with self.subTest(left=left, right=right):
                self.assertTrue(ci.same(left, right))
                self.assertNotEqual(second_reuse.label_key(left), second_reuse.label_key(right))

    def test_safe_spacing_and_kind_case(self):
        for left, right in [
            (" lemma  3(i)", "LEMMA 3 (i)"),
            (" Theorem\t2.7\n(upper  bound) ", UPPER),
            ("PROPOSITION 1 (X + y)", "Proposition 1 (X + y)"),
            ("Thm. 3(i)", "THM.3 (i)"),
        ]:
            with self.subTest(left=left, right=right):
                self.assertEqual(second_reuse.label_key(left), second_reuse.label_key(right))


class DeskFixture(unittest.TestCase):
    def setUp(self):
        self.state = {"forms": {}, "claims": {}}
        self.files = {}
        self.module_path = Mock(side_effect=self.files.__getitem__)
        self.guard = Mock(return_value=[])
        self.done = Mock(return_value=False)
        for obj, name, stub in [
            (ai_desk.lean_check, "module_path", self.module_path),
            (ai_desk.lean_check, "guard", self.guard),
            (ai_desk.lean_desk, "second_done", self.done),
        ]:
            replacement = patch.object(obj, name, stub)
            replacement.start()
            self.addCleanup(replacement.stop)

    def claim(self, fid, label, number=1, original=""):
        cid = f"{fid}.claim_{number}"
        c = dict(id=cid, form=fid, paper="paper-a", label=label, original=original,
                 status="pending")
        self.state["claims"][cid] = c
        return c

    def first(self, fid, label=UPPER, original=""):
        self.state["forms"][fid] = dict(id=fid, paper="paper-a", version=1, user="author")
        return self.claim(fid, label, original=original)

    def second(self, source, fid=None, at="01", original="p. 7"):
        if fid is None:
            fid = source["id"].replace(".claim_", "s")
        sf = dict(id=fid, paper="paper-a", version=1, user=ai_desk.lean_desk.AI_USER,
                  second_of=source["id"], at=at)
        self.state["forms"][fid] = sf
        sc = self.claim(fid, source["label"], original=original)
        sc["status"] = "second"
        path = Mock()
        path.exists.return_value = True
        path.read_text.return_value = (
            f"set_option autoImplicit false\r\nnamespace Audit.{fid}\r\n"
            f"-- {fid}\r\nend Audit.{fid}\r\n"
        )
        self.files[f"Audit.{fid}"] = path
        return sf, sc

    def pair(self):
        target = self.first("A20")
        source = self.first("A10")
        sf, sc = self.second(source)
        return target, source, sf, sc


class ReuseTests(DeskFixture):
    def test_real_status_layout_and_numbered_source(self):
        target = self.first("A20", original="\tp.   7 ")
        self.first("A123", EQUALITY)
        source = self.claim("A123", UPPER, number=2, original="p. 7")
        sf, sc = self.second(source)
        self.assertEqual(sf["id"], "A123s2")
        self.assertEqual(sc["id"], "A123s2.claim_1")
        self.assertNotIn("status", sf)
        self.assertNotIn("status", self.state["forms"]["A123"])
        self.assertEqual(sc["status"], "second")
        for status in ("pending", "proved", "refuted", "frozen"):
            with self.subTest(status=status):
                source["status"] = status
                self.assertEqual(ai_desk._reusable_second(self.state, target),
                                 ("-- A123s2\n", "p. 7"))

    def test_form_status_cannot_stand_in_for_claim_status(self):
        target, source, sf, sc = self.pair()
        sf["status"] = "second"
        for record, status in [(source, "retired"), (target, "retired"),
                               (source, "second"), (sc, "pending"), (sc, "retired")]:
            with self.subTest(claim=record["id"], status=status):
                with patch.dict(record, status=status):
                    self.assertIsNone(ai_desk._reusable_second(self.state, target))
        for record in (source, target, sc):
            with patch.dict(record):
                del record["status"]
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_accounts_paper_and_version_come_from_metadata(self):
        with patch.object(ai_desk.lean_desk, "AI_USER", "robot-46"):
            target, source, sf, sc = self.pair()
            for form in self.state["forms"].values():
                form.update(paper="work-982", version="v3b")
            for claim in (target, source, sc):
                claim["paper"] = "work-982"
            self.state["forms"]["A20"]["user"] = "another-author"
            self.assertEqual(ai_desk._reusable_second(self.state, target),
                             ("-- A10s1\n", "p. 7"))
            for fid in ("A10", "A20"):
                form = self.state["forms"][fid]
                for user in ("", None, [], sf["user"]):
                    with patch.dict(form, user=user):
                        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_called_once_with("Audit.A10s1")

    def test_wrong_second_id_even_when_keys_and_links_agree(self):
        target = self.first("A20")
        source = self.first("A10")
        for fid in ("A10s2", "A11s1", "A10s0", "A10s01", "A10s1.extra",
                    "../A10s1", "A10s1/../A20", "A10s1\n"):
            with self.subTest(fid=fid):
                self.second(source, fid=fid)
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_invalid_first_and_claim_numbers_cannot_build_a_path(self):
        target = self.first("A20")
        for fid in ("A0", "A01", "A-1", "A１２", "A7.a", "../A7", "A1/A2", "A10s2"):
            self.second(self.first(fid))
        self.first("A10", EQUALITY)
        for n in ("0", "-1", "01", "１", "1.0", "1/2", "1\n", "1.claim_2"):
            self.second(self.claim("A10", UPPER, number=n))
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_invalid_text_is_not_treated_as_a_missing_hint(self):
        target, source, sf, sc = self.pair()
        for row in (target, source, sc):
            for field in ("label", "original", "id", "form", "status"):
                for value in (None, 123, [], {}):
                    with self.subTest(claim=row["id"], field=field, value=value):
                        with patch.dict(row, {field: value}):
                            self.assertIsNone(ai_desk._reusable_second(self.state, target))
        for version in (True, 1.0, {}, []):
            with patch.dict(sf, version=version):
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_bad_target_and_unreadable_redo_count_fall_back(self):
        target, _, _, _ = self.pair()
        for bad in (None, [], "A20.claim_1", {}, dict(target, id=["A20.claim_1"])):
            with self.subTest(bad=bad):
                self.assertIsNone(ai_desk._reusable_second(self.state, bad))
        for value in (None, "unknown", [], -1, True):
            with patch.dict(target, second_redos=value):
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_conflicting_authorship_never_reads_source(self):
        target, source, _, sc = self.pair()
        for row in (target, source, sc):
            with self.subTest(row=row['id']), patch.dict(row, user="other"):
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_legacy_redone_marker_still_requires_equivalence(self):
        target, _, _, _ = self.pair()
        target['second_redone'] = '2026-01-01T00:00:00Z'
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.done.assert_called_once()

    def test_old_search_hit_must_not_reuse_equality_for_upper(self):
        target = self.first("A20")
        _, sc = self.second(self.first("A10", EQUALITY))
        # 旧复用条件也是现有检索行为，仍然能搜到这条。
        self.assertTrue(ci.same(sc["label"], target["label"]))
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_second_label_cannot_override_its_source(self):
        target = self.first("A20")
        _, sc = self.second(self.first("A10", EQUALITY))
        sc["label"] = UPPER
        self.assertIsNone(ai_desk._reusable_second(self.state, target))

    def test_second_must_agree_with_both_firsts(self):
        target, _, _, sc = self.pair()
        sc["label"] = EQUALITY
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_missing_or_blank_label_on_any_link(self):
        for which in (0, 1, 3):
            for label in (None, "", " \t\n", 123):
                with self.subTest(record=which, label=label):
                    records = self.pair()
                    records[which]["label"] = label
                    self.assertIsNone(ai_desk._reusable_second(self.state, records[0]))
        self.module_path.assert_not_called()

    def test_no_self_or_sibling_reuse(self):
        target = self.first("A20")
        self.second(target)
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        sibling = self.claim("A20", UPPER, number=2)
        self.second(sibling)
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_repeated_label_in_either_submission_is_ambiguous(self):
        target, source, _, _ = self.pair()
        target["original"] = source["original"] = "p. 7"
        for fid in ("A20", "A10"):
            with self.subTest(form=fid):
                sibling = self.claim(fid, "THEOREM 2.7(upper bound)", 2, "p. 8")
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
                del self.state["claims"][sibling["id"]]
        self.module_path.assert_not_called()

    def test_conflicting_locations_require_positive_agreement(self):
        target = self.first("A20", original="p. 7")
        self.second(self.first("A11", original="p. 8"), fid="A11s1", at="02")
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        source = self.first("A10", original=" p.   7 ")
        self.second(source)
        target["original"] = ""
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        target["original"] = "p. 7"
        source["original"] = ""
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        source["original"] = " p.   7 "
        self.assertEqual(ai_desk._reusable_second(self.state, target),
                         ("-- A10s1\n", "p. 7"))
        self.module_path.assert_called_once_with("Audit.A10s1")

    def test_conflicting_second_locations_are_not_resolved_by_recency(self):
        target, _, _, _ = self.pair()
        self.second(self.first("A11"), fid="A11s1", at="02", original="p. 8")
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()
        target["original"] = "p. 7"
        self.assertEqual(ai_desk._reusable_second(self.state, target),
                         ("-- A10s1\n", "p. 7"))
        self.module_path.assert_called_once_with("Audit.A10s1")

    def test_second_location_contradicts_its_own_source(self):
        target, source, _, _ = self.pair()
        source["original"] = "p. 8"
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_other_versions_or_papers_do_not_create_ambiguity(self):
        target, source, _, sc = self.pair()
        source["original"] = "p. 7"
        sc["original"] = ""
        self.first("A30", original="p. 8")
        self.state["forms"]["A30"]["version"] = 2
        other = self.first("A31", original="p. 9")
        self.state["forms"]["A31"]["paper"] = other["paper"] = "paper-b"
        self.assertEqual(ai_desk._reusable_second(self.state, target), ("-- A10s1\n", ""))

    def test_newer_false_hit_does_not_hide_older_match(self):
        target = self.first("A20")
        self.second(self.first("A10"))
        self.second(self.first("A11", EQUALITY), fid="A11s1", at="02", original="p. 8")
        self.assertEqual(ai_desk._reusable_second(self.state, target),
                         ("-- A10s1\n", "p. 7"))

    def test_resubmission_uses_checked_source_and_second_location(self):
        target = self.first("A20", " THEOREM   2.7 (upper  bound) ")
        self.second(self.first("A10"))
        self.assertEqual(ai_desk._reusable_second(self.state, target),
                         ("-- A10s1\n", "p. 7"))
        self.module_path.assert_called_once_with("Audit.A10s1")
        self.files["Audit.A10s1"].read_text.assert_called_once_with(encoding="utf-8")
        self.guard.assert_called_once_with("-- A10s1\n")

    def test_malformed_links_and_inactive_forms(self):
        target, source, sf, sc = self.pair()
        current = self.state["forms"]["A20"]
        old = self.state["forms"]["A10"]
        for record, field, bad in [
            (sf, "user", "someone-else"),
            (sc, "status", "superseded"),
            (sc, "status", None),
            (sf, "id", "A20"),
            (sf, "second_of", ""),
            (sf, "second_of", "A99.claim_1"),
            (sf, "second_of", sc["id"]),
            (sf, "second_of", [source["id"]]),
            (old, "second_of", "A42.claim_1"),
            (old, "status", "second"),
            (old, "status", "withdrawn"),
            (old, "status", "inactive"),
            (old, "id", "A99"),
            (current, "id", "A99"),
            (source, "id", target["id"]),
            (source, "form", target["form"]),
            (sc, "id", source["id"]),
            (sc, "form", source["form"]),
            (target, "form", "A99"),
            *[(r, "paper", "paper-b") for r in (target, current, old, source, sf, sc)],
            *[(r, "version", 2) for r in (current, old, sf)],
        ]:
            with self.subTest(record=record["id"], field=field, bad=bad):
                with patch.dict(record, {field: bad}):
                    self.assertIsNone(ai_desk._reusable_second(self.state, target))
        for version in (None, "", "   "):
            current["version"] = old["version"] = sf["version"] = version
            self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_missing_rows(self):
        target, source, _, sc = self.pair()
        for table, key in [("claims", c["id"]) for c in (target, source, sc)] + [
            ("forms", "A10"), ("forms", "A20"),
        ]:
            with self.subTest(table=table, key=key):
                with patch.dict(self.state[table]):
                    del self.state[table][key]
                    self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_broken_newer_record_cannot_interrupt_search(self):
        target, _, _, _ = self.pair()
        newer = self.first("A11")
        sf, sc = self.second(newer, fid="A11s1", at="02")
        for table, key in [("claims", newer["id"]), ("claims", sc["id"]),
                           ("forms", "A11"), ("forms", sf["id"])]:
            with self.subTest(table=table, key=key):
                with patch.dict(self.state[table], {key: None}):
                    self.assertEqual(ai_desk._reusable_second(self.state, target),
                                     ("-- A10s1\n", "p. 7"))
        self.assertEqual(self.module_path.call_args_list, [call("Audit.A10s1")] * 4)

    def test_missing_paper_is_not_a_shared_scope(self):
        target, _, _, _ = self.pair()
        for table in self.state.values():
            for row in table.values():
                row["paper"] = "   "
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_differ_always_blocks_even_if_done(self):
        target, source, _, _ = self.pair()
        source["differ"] = {"outcome": "different"}
        self.done.return_value = True
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.module_path.assert_not_called()

    def test_bad_history_does_not_hide_an_older_eligible_source(self):
        target, _, _, _ = self.pair()
        newer = self.first("A11")
        self.second(newer, fid="A11s1", at="02")
        for history in ("unknown", {"tries": None}, {"tries": -1}):
            with self.subTest(history=history):
                newer["ai_equiv"] = history
                self.assertEqual(ai_desk._reusable_second(self.state, target),
                                 ("-- A10s1\n", "p. 7"))

    def test_numeric_times_and_missing_time(self):
        target, _, sf, _ = self.pair()
        del sf["at"]
        self.second(self.first("A11"), fid="A11s1", at=9)
        self.second(self.first("A12"), fid="A12s1", at=10)
        self.assertEqual(ai_desk._reusable_second(self.state, target),
                         ("-- A12s1\n", "p. 7"))

    def test_redo_and_exhausted_history_require_proven_equivalence(self):
        for tries, redos in [(0, 1), (ai_desk.TRIES, 0), (ai_desk.TRIES + 1, 2)]:
            with self.subTest(tries=tries, redos=redos):
                target, source, _, _ = self.pair()
                target["second_redos"] = redos
                source["ai_equiv"] = {"tries": tries}
                self.done.return_value = False
                self.module_path.reset_mock()
                self.assertIsNone(ai_desk._reusable_second(self.state, target))
                self.module_path.assert_not_called()
                self.done.assert_called_with(self.state, source)
                self.done.return_value = True
                self.assertEqual(ai_desk._reusable_second(self.state, target),
                                 ("-- A10s1\n", "p. 7"))

    def test_tries_below_limit_do_not_require_equivalence(self):
        target, source, _, _ = self.pair()
        source["ai_equiv"] = {"tries": ai_desk.TRIES - 1}
        self.assertIsNotNone(ai_desk._reusable_second(self.state, target))
        self.done.assert_not_called()

    def test_newest_valid_then_fallback_on_history_file_or_guard_failure(self):
        target, _, _, _ = self.pair()
        newer = self.first("A11")
        self.second(newer, fid="A11s1", at="02", original="p.  7")
        path = self.files["Audit.A11s1"]
        self.assertEqual(ai_desk._reusable_second(self.state, target),
                         ("-- A11s1\n", "p.  7"))
        older = ("-- A10s1\n", "p. 7")
        with patch.dict(newer, differ=True):
            self.assertEqual(ai_desk._reusable_second(self.state, target), older)
        path.exists.return_value = False
        self.assertEqual(ai_desk._reusable_second(self.state, target), older)
        path.exists.return_value = True
        path.read_text.side_effect = FileNotFoundError()
        self.assertEqual(ai_desk._reusable_second(self.state, target), older)
        path.read_text.side_effect = None
        self.guard.reset_mock()
        self.guard.side_effect = [["blocked"], []]
        self.assertEqual(ai_desk._reusable_second(self.state, target), older)
        self.assertEqual(self.guard.call_args_list, [call("-- A11s1\n"), call("-- A10s1\n")])

    def test_no_usable_file_falls_back_to_blind_writing(self):
        target, _, _, _ = self.pair()
        self.guard.return_value = ["blocked"]
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        self.guard.return_value = []
        path = self.files["Audit.A10s1"]
        path.read_text.return_value = b"invalid"
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        path.read_text.return_value = "namespace Audit.A10s1\nend Audit.A10s1\n"
        self.assertIsNone(ai_desk._reusable_second(self.state, target))
        path.exists.return_value = False
        self.assertIsNone(ai_desk._reusable_second(self.state, target))

    def test_many_candidates_share_one_scan_without_reading_files(self):
        class CountScans(dict):
            scans = 0

            def items(self):
                self.scans += 1
                return super().items()

            def values(self):
                self.scans += 1
                return super().values()

            def __iter__(self):
                self.scans += 1
                return super().__iter__()

        target = self.first("A20")
        for i in range(30, 60):
            self.second(self.first(f"A{i}"), fid=f"A{i}s1", at=str(i))
        tables = {k: CountScans(v) for k, v in self.state.items()}
        matches = list(second_reuse.matching_seconds(tables, target, ai_desk.lean_desk.AI_USER))
        self.assertEqual(len(matches), 30)
        self.assertEqual(matches[0][0]["id"], "A59s1")
        self.assertEqual(tables["claims"].scans, 1)
        self.assertEqual(tables["forms"].scans, 0)
        self.module_path.assert_not_called()


class QuotationTests(DeskFixture):
    def setUp(self):
        super().setUp()
        self.target = self.first("A20", original="For all x,\n  f(x) ≤ M.")
        self.source = self.first("A10", original="For all x, f(x) ≤ M.")
        self.sf, self.sc = self.second(self.source, original="Let M be fixed.\nFor all x, f(x) ≤ M.")

    def reuse(self):
        return ai_desk._reusable_second(self.state, self.target)

    def test_only_proven_second_can_use_a_different_quotation(self):
        self.done.return_value = True
        self.assertIsNone(self.reuse())
        with patch.dict(vars(ai_desk.lean_desk)):
            del ai_desk.lean_desk.blind_equivalent
            self.assertIsNone(self.reuse())
        with patch.object(ai_desk.lean_desk, "blind_equivalent") as proof:
            for value in (False, None, 1):
                proof.return_value = value
                self.assertIsNone(self.reuse())
            self.module_path.assert_not_called()
            proof.reset_mock()
            proof.return_value = True
            self.assertEqual(self.reuse(), ("-- A10s1\n", self.sc["original"]))
            proof.assert_called_once_with(self.state, self.source)
        self.done.assert_not_called()
        self.guard.assert_called_once_with("-- A10s1\n")

    @patch.object(ai_desk.lean_desk, "blind_equivalent")
    def test_proof_is_specific_to_the_candidate(self, proof):
        newer = self.first("A11", original=self.source["original"])
        self.second(newer, at="02", original=self.sc["original"])
        proof.side_effect = lambda s, orig_c: orig_c is self.source
        self.assertEqual(self.reuse(), ("-- A10s1\n", self.sc["original"]))
        self.module_path.assert_called_once_with("Audit.A10s1")

    @patch.object(ai_desk.lean_desk, "blind_equivalent", return_value=True)
    def test_proof_cannot_override_conflicting_or_empty_first_quotes_or_labels(self, proof):
        for row, field, bad in [
            (self.source, "original", "For all x, f(x) ≥ M."),
            (self.target, "original", "For all x, f(x) ≤ M. Equality iff x = 0."),
            (self.source, "original", "  "), (self.target, "original", ""),
            (self.source, "label", EQUALITY), (self.sc, "label", EQUALITY),
            (self.target, "label", EQUALITY), (self.source, "status", "retired"),
            (self.sc, "status", "pending"), (self.sf, "second_of", self.target["id"]),
        ]:
            with self.subTest(row=row["id"], field=field, bad=bad), patch.dict(row, {field: bad}):
                self.assertIsNone(self.reuse())
        proof.assert_not_called()
        self.module_path.assert_not_called()

    @patch.object(ai_desk.lean_desk, "blind_equivalent", return_value=True)
    def test_second_quote_conflict_cannot_hide_a_duplicate_in_either_form(self, proof):
        for fid in ("A10", "A20"):
            with self.subTest(fid=fid), patch.dict(self.state["claims"]):
                self.claim(fid, "THEOREM 2.7(upper bound)", 2, self.source["original"])
                self.assertIsNone(self.reuse())
        proof.assert_not_called()
        self.module_path.assert_not_called()

    @patch.object(ai_desk.lean_desk, "blind_equivalent", return_value=True)
    def test_history_and_source_checks_still_apply(self, proof):
        with patch.dict(self.source, differ=True):
            self.assertIsNone(self.reuse())
        with patch.dict(self.source, ai_equiv={"tries": ai_desk.TRIES}):
            self.assertIsNone(self.reuse())
        with patch.dict(self.target, second_redos=1):
            self.assertIsNone(self.reuse())
        self.module_path.assert_not_called()
        self.files["Audit.A10s1"].exists.return_value = False
        self.assertIsNone(self.reuse())
        self.files["Audit.A10s1"].exists.return_value = True
        self.guard.return_value = ["blocked"]
        self.assertIsNone(self.reuse())
        self.guard.assert_called_once_with("-- A10s1\n")

    @patch.object(ai_desk.lean_desk, "blind_equivalent", return_value=True)
    def test_offline_diagnosis_keeps_the_risk(self, proof):
        self.second(self.target, original=self.target["original"])
        hashes = dict.fromkeys(("A10s1", "A20s1"), "a" * 64)
        report = second_reuse.diagnose_reuse(self.state, ai_desk.lean_desk.AI_USER, hashes)
        self.assertEqual(report["items"], [
            {"claim_ids": ["A10.claim_1", "A20.claim_1"], "reason": "location_conflict"},
        ])
        proof.assert_not_called()


class DiagnosticTests(DeskFixture):
    digest = "ab12" * 16

    def report(self, hashes, **kwargs):
        return second_reuse.diagnose_reuse(
            self.state, ai_desk.lean_desk.AI_USER, hashes, **kwargs)

    def test_siblings_report_is_read_only_and_contains_only_ids_and_reason(self):
        first = self.first("A123")
        sibling = self.claim("A123", EQUALITY, number=2)
        self.second(first)
        self.second(sibling)
        first["ai_equiv"] = {"result": "private-result"}
        sibling["differ"] = {"comment": "not for export"}
        hashes = {"A123s2": self.digest.upper(), "A123s1": self.digest}
        before = deepcopy((self.state, hashes))
        report = self.report(hashes)
        self.assertEqual(json.loads(json.dumps(report)), {
            "items": [{"claim_ids": ["A123.claim_1", "A123.claim_2"],
                       "reason": "same_form"}],
            "total": 1, "truncated": False,
        })
        self.assertEqual(before, (self.state, hashes))
        self.module_path.assert_not_called()
        self.guard.assert_not_called()
        self.done.assert_not_called()

    def test_requires_wide_hit_and_strict_conflict(self):
        self.second(self.first("A10"))
        other = self.first("A20")
        _, sc = self.second(other)
        hashes = {"A10s1": self.digest, "A20s1": self.digest}
        for label in (UPPER, " THEOREM   2.7(upper bound)", "Lemma 7"):
            other["label"] = sc["label"] = label
            self.assertEqual(self.report(hashes), {"items": [], "total": 0, "truncated": False})
        other["label"] = sc["label"] = EQUALITY
        self.assertEqual(self.report(hashes)["items"], [
            {"claim_ids": ["A10.claim_1", "A20.claim_1"], "reason": "label_mismatch"},
        ])
        other["label"] = UPPER
        self.assertEqual(self.report(hashes)["items"][0]["reason"], "second_label_mismatch")
        sc["label"] = UPPER
        sc["original"] = "p. 8"
        self.assertEqual(self.report(hashes)["items"][0]["reason"], "location_conflict")

    def test_never_group_across_scope_or_bad_digest_or_broken_link(self):
        self.second(self.first("A10"))
        other = self.first("A20", EQUALITY)
        sf, sc = self.second(other)
        old = self.state["forms"]["A20"]
        hashes = {"A10s1": self.digest, "A20s1": self.digest}
        self.assertEqual(self.report(hashes)["total"], 1)
        for digest in (None, "", "g"*64, self.digest[:-1], self.digest + "\n", [], 123):
            with self.subTest(digest=digest):
                self.assertEqual(self.report(dict.fromkeys(hashes, digest))["total"], 0)
        self.assertEqual(self.report({"A10s1": self.digest})["total"], 0)
        self.assertEqual(self.report(dict(hashes, A20s1="f"*64))["total"], 0)
        with patch.dict(sf, version="v2"), patch.dict(old, version="v2"):
            self.assertEqual(self.report(hashes)["total"], 0)
        with patch.dict(sf, paper="B"), patch.dict(old, paper="B"), \
                patch.dict(other, paper="B"), patch.dict(sc, paper="B"):
            self.assertEqual(self.report(hashes)["total"], 0)
        for row, key, bad in [
            (sf, "second_of", "A10.claim_1"), (sf, "user", "other"),
            (sc, "status", "pending"), (other, "status", "retired"),
            (sc, "label", []), (other, "original", {}), (sc, "form", "A10s1"),
        ]:
            with patch.dict(row, {key: bad}):
                self.assertEqual(self.report(hashes)["total"], 0)

    def test_repeated_candidates_count_pairs_but_report_one_example(self):
        hashes = {}
        for i in range(10, 40):
            sf, _ = self.second(self.first(f"A{i}", UPPER if i < 30 else EQUALITY))
            hashes[sf["id"]] = self.digest
        with patch.object(ci, "same", wraps=ci.same) as check:
            report = self.report(hashes)
            self.assertEqual(check.call_count, 1)
        self.assertEqual(report, {
            "items": [{"claim_ids": ["A10.claim_1", "A30.claim_1"],
                       "reason": "label_mismatch"}],
            "total": 200, "truncated": True,
        })

    def test_limit_and_order_do_not_depend_on_insertion(self):
        hashes = {}
        for i in range(16):
            sf, _ = self.second(self.first(f"A{i+10}", f"Theorem 2.7 (part {i})"))
            hashes[sf["id"]] = self.digest
        full = self.report(hashes, limit=99999)
        self.assertEqual(full["total"], 120)
        self.assertEqual(len(full["items"]), 100)
        self.assertTrue(full["truncated"])
        for table in self.state:
            self.state[table] = dict(reversed(list(self.state[table].items())))
        reversed_hashes = dict(reversed(list(hashes.items())))
        short = self.report(reversed_hashes, limit=3)
        self.assertEqual(short, {"items": full["items"][:3], "total": 120, "truncated": True})
        self.assertEqual(self.report(hashes, limit=0),
                         {"items": [], "total": 120, "truncated": True})


if __name__ == "__main__":
    unittest.main()
