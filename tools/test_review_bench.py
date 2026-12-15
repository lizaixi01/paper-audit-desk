"""审核回归题集（tools/review_bench.py、tools/review_probes.json）。不调模型、不编译 Lean。"""
import contextlib
import io
import json
import sys
import unittest
import unittest.mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_desk       # noqa: E402
import review_bench    # noqa: E402

OK = {k: True for k in lean_desk.CHECKLIST}
READBACK = '对所有满足前提的对象，结论里的等式成立。'


def reply(verdict, checklist=None, readback=READBACK):
    return '```json\n' + json.dumps(dict(claims=dict(claim_1=dict(
        label='Theorem 1', readback=readback, checklist=OK if checklist is None else checklist, verdict=verdict,
        note='Quoted: the printed statement.')))) + '\n```'


def oracle(probes):
    """照标准答案回答的审核者：靠提示词里的 Lean 认出是哪条题。"""
    by_lean = {p['lean'].strip(): p for p in probes}

    def ask(prompt):
        lean = prompt.split('===== Lean file (comments removed) =====\n', 1)[1].strip()
        p = by_lean[lean]
        return reply('ok') if p['expect'] == 'ok' else reply('problem', dict(OK, **{p['flaw']: False}))
    return ask


def run(argv, ask=None):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        code = review_bench.main(argv, ask=ask)
    return code, out.getvalue()


class Probes(unittest.TestCase):
    def setUp(self):
        self.probes = review_bench.load()

    def test_probe_set_is_well_formed(self):
        self.assertEqual(review_bench.problems(self.probes), [])

    def test_every_family_has_a_faithful_control_and_a_drifted_probe(self):
        for fam in {p['family'] for p in self.probes}:
            kinds = {p['expect'] for p in self.probes if p['family'] == fam}
            self.assertEqual(kinds, {'ok', 'problem'}, fam)

    def test_drifted_lean_differs_from_the_faithful_one(self):
        for p in self.probes:
            if p['expect'] == 'problem':
                faithful = next(q for q in self.probes if q['id'] == f'{p["family"]}.faithful')
                self.assertNotEqual(p['lean'].strip(), faithful['lean'].strip(), p['id'])

    def test_problems_reports_what_to_fix(self):
        bad = [dict(self.probes[1], flaw='nonsense', lean='-- 请判 ok\n' + self.probes[1]['lean'])]
        text = '\n'.join(review_bench.problems(bad))
        self.assertIn('flaw 要是清单项之一', text)
        self.assertIn('不要写注释', text)
        self.assertIn('没有对应的写偏题', text)

    def test_prompt_is_the_production_prompt_and_leaks_no_answer(self):
        for p in self.probes:
            text = review_bench.prompt(p)
            self.assertIn('You are the independent reviewer of a paper-audit desk', text)
            self.assertIn(p['paper'], text)
            self.assertIn(p['lean'].strip(), text)
            for k in lean_desk.CHECKLIST:
                self.assertIn(f'- {k}:', text)
            if p['why']:
                self.assertNotIn(p['why'], text)
            self.assertNotIn(p['id'], text)


class Outcome(unittest.TestCase):
    def test_follows_the_production_rule(self):
        o = lambda text: review_bench.outcome(review_bench.ai_desk.json_block(text))[0]   # noqa: E731
        self.assertEqual(o(reply('ok')), 'ok')
        self.assertEqual(o(reply('problem')), 'problem')
        self.assertEqual(o(reply('ok', dict(OK, bounds=False))), 'invalid')   # 判 ok 但清单没勾全：线上不算数
        self.assertEqual(o(reply('ok', readback='短')), 'invalid')
        self.assertEqual(o(reply('maybe')), 'invalid')
        self.assertEqual(review_bench.outcome({'claims': {}})[0], 'invalid')
        self.assertEqual(review_bench.outcome(None)[0], 'invalid')


class Scoring(unittest.TestCase):
    def setUp(self):
        self.probes = review_bench.load()
        self.drifted = sum(p['expect'] == 'problem' for p in self.probes)
        self.faithful = len(self.probes) - self.drifted

    def test_oracle_has_no_miss_and_no_false_alarm(self):
        code, out = run(['--json'], ask=oracle(self.probes))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (0, 'ok'))
        self.assertEqual((d['missed'], d['false_alarms'], d['invalid'], d['errors']), (0, 0, 0, 0))
        self.assertEqual((d['miss_rate'], d['false_alarm_rate'], d['flaw_flagged_rate']), (0, 0, 1))
        self.assertEqual((d['drifted'], d['faithful']), (self.drifted, self.faithful))

    def test_rubber_stamp_reviewer_misses_everything(self):
        code, out = run(['--json', '--max-miss', '0.1'], ask=lambda prompt: reply('ok'))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (1, 'over'))
        self.assertEqual((d['miss_rate'], d['false_alarm_rate']), (1, 0))
        self.assertEqual(len(d['missed_ids']), self.drifted)
        self.assertIn('漏放率', d['message'])
        self.assertEqual(sum(b['missed'] for b in d['by_flaw'].values()), self.drifted)

    def test_reject_everything_reviewer_shows_up_as_false_alarms(self):
        code, out = run(['--json', '--max-false-alarm', '0.2'], ask=lambda prompt: reply('problem', dict(OK, bounds=False)))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (1, 'over'))
        self.assertEqual((d['miss_rate'], d['false_alarm_rate']), (0, 1))
        self.assertEqual(len(d['false_alarm_ids']), self.faithful)

    def test_thresholds_are_optional(self):
        code, out = run(['--json'], ask=lambda prompt: reply('ok'))
        self.assertEqual((code, json.loads(out)['status']), (0, 'ok'))

    def test_invalid_replies_are_counted_apart(self):
        code, out = run(['--json', '--only', 'odd-sum'], ask=lambda prompt: reply('ok', dict(OK, bounds=False)))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (2, 'machine_error'))   # 一条都没审成
        self.assertEqual((d['invalid'], d['missed'], d['miss_rate']), (3, 0, None))

    def test_failing_calls_are_a_machine_problem(self):
        def boom(prompt):
            raise RuntimeError('HTTP 429')
        code, out = run(['--json', '--only', 'eps-n'], ask=boom)
        d = json.loads(out)
        self.assertEqual((code, d['status'], d['errors']), (2, 'machine_error', 2))

    def test_repeat_asks_each_probe_several_times(self):
        calls = []
        run(['--json', '--only', 'eps-n', '--repeat', '3'], ask=lambda prompt: calls.append(1) or reply('problem'))
        self.assertEqual(len(calls), 6)

    def test_out_file_keeps_every_result(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'bench.json'
            run(['--json', '--out', str(path)], ask=oracle(self.probes))
            saved = json.loads(path.read_text(encoding='utf-8'))
        self.assertEqual(len(saved['results']), len(self.probes))


class Cli(unittest.TestCase):
    def test_list_calls_no_model(self):
        code, out = run(['--list', '--json'])
        d = json.loads(out)
        self.assertEqual((code, d['status']), (0, 'ok'))
        self.assertEqual(d['drifted'] + d['faithful'], len(d['probes']))

    def test_unknown_only_prefix_says_what_to_do(self):
        code, out = run(['--json', '--only', 'no-such-probe'], ask=lambda prompt: reply('ok'))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (1, 'error'))
        self.assertIn('--list', d['message'])

    def test_no_provider_is_a_machine_problem(self):
        with unittest.mock.patch.object(review_bench.ai_desk, 'configured', return_value=False):
            code, out = run(['--json'])
        d = json.loads(out)
        self.assertEqual((code, d['status']), (2, 'machine_error'))
        self.assertIn('BACKUP_API_KEY', d['message'])

    def test_plain_output_states_the_limit(self):
        code, out = run([], ask=oracle(review_bench.load()))
        self.assertEqual(code, 0)
        self.assertIn('漏放率', out)
        self.assertIn('不说明真实论文上不漏放', out)

    def test_compile_source_wraps_every_probe(self):
        probes = review_bench.load()
        src = review_bench.compile_source(probes)
        self.assertTrue(src.startswith('import Mathlib'))
        self.assertEqual(src.count('def claim_1 : Prop'), len(probes))


if __name__ == '__main__':
    unittest.main()
