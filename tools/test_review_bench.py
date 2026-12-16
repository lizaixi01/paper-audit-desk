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
        self.assertIn('flaw 和 also 要是清单项', text)
        self.assertIn('不要写注释', text)
        self.assertIn('level 要是', '\n'.join(review_bench.problems([dict(self.probes[1], level='x')])))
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
        self.assertEqual(o(reply('problem').replace('Quoted: the printed statement.', '')), 'invalid')   # 判 problem 没写 note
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
        self.assertEqual((d['missed'], d['false_alarms'], d['invalid'], d['errors'], d['unjudged']), (0, 0, 0, 0, 0))
        self.assertEqual((d['miss_rate'], d['false_alarm_rate'], d['flaw_flagged_rate']), (0, 0, 1))
        self.assertEqual((d['drifted_runs'], d['faithful_runs'], d['runs']), (self.drifted, self.faithful, len(self.probes)))
        self.assertEqual((d['missed_ids'], d['false_alarm_ids']), ({}, {}))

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

    def test_flaw_flagged_accepts_the_listed_alternatives(self):
        p = next(p for p in self.probes if p['also'])
        r = review_bench.run_one(p, lambda prompt: reply('problem', dict(OK, **{p['also'][0]: False})))
        self.assertEqual((r['got'], r['flaw_flagged']), ('problem', True))
        other = next(k for k in lean_desk.CHECKLIST if k not in [p['flaw']] + p['also'])
        r = review_bench.run_one(p, lambda prompt: reply('problem', dict(OK, **{other: False})))
        self.assertEqual((r['got'], r['flaw_flagged']), ('problem', False))

    def test_unjudged_runs_stay_out_of_both_rates_and_fail_the_run_when_many(self):
        family = next(iter({p['family'] for p in self.probes}))
        n = sum(p['family'] == family for p in self.probes)
        code, out = run(['--json', '--only', family], ask=lambda prompt: reply('ok', dict(OK, bounds=False)))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (2, 'machine_error'))
        self.assertEqual((d['invalid'], d['unjudged'], d['missed'], d['miss_rate']), (n, n, 0, None))
        self.assertIn('review_bench.py', d['next'])

    def test_partial_failures_are_a_machine_problem_not_a_score(self):
        """三分之一的调用限流：样本不全，不能照样报 ok（独立审核查出来的）。"""
        calls = []

        def flaky(prompt):
            calls.append(1)
            if len(calls) % 3 == 0:
                raise RuntimeError('HTTP 429 rate limited')
            return reply('ok')
        code, out = run(['--json', '--workers', '1', '--max-miss', '1'], ask=flaky)
        d = json.loads(out)
        self.assertEqual((code, d['status']), (2, 'machine_error'))
        self.assertEqual(d['errors'], len(self.probes) // 3)
        self.assertEqual(d['error_samples'], ['HTTP 429 rate limited'])
        self.assertIn('HTTP 429', d['message'])
        self.assertIn('不作数', d['message'])
        code, out = run(['--workers', '1'], ask=flaky)   # 给人看的输出也要说出原因
        self.assertEqual(code, 2)
        self.assertIn('HTTP 429', out)

    def test_a_few_failures_are_reported_with_judged_denominators(self):
        calls = []

        def one_bad(prompt):
            calls.append(1)
            if len(calls) == 1:
                raise RuntimeError('timeout')
            return reply('ok')
        code, out = run(['--json', '--workers', '1'], ask=one_bad)
        d = json.loads(out)
        self.assertEqual((code, d['status'], d['unjudged']), (0, 'ok', 1))
        self.assertEqual(d['drifted_judged'] + d['faithful_judged'], len(self.probes) - 1)
        self.assertEqual(d['miss_rate'], 1)                       # 分母是判成了的次数，不是全量
        self.assertIn(f'{d["missed"]}/{d["drifted_judged"]} 次', d['message'])
        self.assertIn('1/30 次没判成'.replace('30', str(len(self.probes))), d['message'])

    def test_repeat_counts_runs_and_says_how_often_each_probe_was_missed(self):
        calls = []

        def sometimes(prompt):
            calls.append(1)
            return reply('ok') if len(calls) == 1 else reply('problem', dict(OK, quantifiers=False))
        code, out = run(['--json', '--only', 'eps-n.swapped', '--repeat', '5', '--workers', '1'], ask=sometimes)
        d = json.loads(out)
        self.assertEqual(len(calls), 5)
        self.assertEqual((d['probes'], d['repeat'], d['drifted_runs'], d['missed']), (1, 5, 5, 1))
        self.assertEqual(d['missed_ids'], {'eps-n.swapped': '1/5'})
        self.assertEqual(d['miss_rate'], 0.2)

    def test_hard_probes_are_scored_apart_from_basic_ones(self):
        hard = [p for p in self.probes if p['level'] == 'hard']
        self.assertTrue(hard and len(hard) < len(self.probes))
        hard_lean = {p['lean'].strip() for p in hard}

        def misses_hard_only(prompt):   # 基础题全对，难题一律放行
            if prompt.split('===== Lean file (comments removed) =====\n', 1)[1].strip() in hard_lean:
                return reply('ok')
            return oracle(self.probes)(prompt)
        code, out = run(['--json'], ask=misses_hard_only)
        d = json.loads(out)
        self.assertEqual((d['by_level']['basic']['miss_rate'], d['by_level']['hard']['miss_rate']), (0, 1))
        self.assertEqual(d['by_level']['hard']['drifted_judged'], sum(p['expect'] == 'problem' for p in hard))
        self.assertEqual(d['by_level']['hard']['false_alarm_rate'], 0)
        code, out = run([], ask=misses_hard_only)
        self.assertIn('hard：漏放', out)
        # 门槛每一档分别比：总体漏放率不到 60%，但 hard 档是 100%
        code, out = run(['--json', '--max-miss', '0.6'], ask=misses_hard_only)
        d = json.loads(out)
        self.assertLess(d['miss_rate'], 0.6)
        self.assertEqual((code, d['status']), (1, 'over'))
        self.assertIn('hard 档漏放率', d['message'])

    def test_empty_filter_names_the_level(self):
        basic = next(p['id'] for p in self.probes if p['level'] == 'basic')
        code, out = run(['--list', '--json', '--level', 'hard', '--only', basic])
        d = json.loads(out)
        self.assertEqual((code, d['status']), (1, 'error'))
        self.assertIn('hard 档里没有', d['message'])

    def test_level_filter(self):
        code, out = run(['--list', '--json', '--level', 'hard'])
        rows = json.loads(out)['probes']
        self.assertTrue(rows)
        self.assertEqual({r['level'] for r in rows}, {'hard'})

    def slow(self, clock, answer=None, seconds=10):
        def ask(prompt):   # 每次调用花 seconds 秒（假时钟）
            clock[0] += seconds
            return (answer or oracle(self.probes))(prompt)
        return ask

    def test_budget_stops_asking_and_scores_what_was_asked(self):
        """第一轮问完、第二轮没问完就到点：每条题都问到了，分数作数，说明少问了多少。"""
        clock, n = [0.0], len(self.probes)
        with unittest.mock.patch.object(review_bench, 'CLOCK', lambda: clock[0]):
            code, out = run(['--json', '--workers', '1', '--repeat', '2', '--budget', str(10 * n + 45)], ask=self.slow(clock))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (0, 'ok'))
        self.assertEqual((d['asked'], d['skipped'], d['runs'], d['unasked']), (n + 5, n - 5, 2 * n, []))
        self.assertEqual((d['unjudged'], d['unjudged_rate'], d['miss_rate']), (0, 0, 0))
        self.assertIn('没来得及问', d['message'])
        self.assertIn('--budget', d['message'])

    def test_probes_never_asked_mean_no_score(self):
        """第一轮都没问完：有题一次没问到，那一档的门槛没比过，不能报 ok（独立审核查出来的）。"""
        clock = [0.0]
        with unittest.mock.patch.object(review_bench, 'CLOCK', lambda: clock[0]):
            code, out = run(['--json', '--workers', '1', '--repeat', '3', '--budget', '95', '--max-miss', '0'], ask=self.slow(clock))
        d = json.loads(out)
        self.assertEqual((code, d['status']), (2, 'machine_error'))
        self.assertEqual((d['asked'], len(d['unasked'])), (10, len(self.probes) - 10))
        self.assertIn('一次都没问到', d['message'])
        self.assertIn('--budget', d['message'])

    def test_levels_are_interleaved_within_a_round(self):
        order = [p['level'] for p in review_bench.interleave(self.probes)]
        self.assertEqual(sorted(p['id'] for p in review_bench.interleave(self.probes)), sorted(p['id'] for p in self.probes))
        self.assertEqual(set(order[:2]), {'basic', 'hard'})
        k = 2 * min(order.count('basic'), order.count('hard'))
        self.assertEqual(order[:k:2].count(order[0]), k // 2)       # 交错到较少的那一档用完为止

    def test_budget_asks_round_by_round(self):
        """到点时每条题问到的次数差不多，不会有的问满、有的一次没问。"""
        clock, asked, n = [0.0], [], len(self.probes)

        def answer(prompt):
            asked.append(prompt)
            return reply('problem', dict(OK, bounds=False))
        with unittest.mock.patch.object(review_bench, 'CLOCK', lambda: clock[0]):
            run(['--json', '--workers', '1', '--repeat', '3', '--budget', str(10 * n + 5)], ask=self.slow(clock, answer))
        self.assertEqual(len(set(asked[:n])), n)          # 第一轮把每条题都问了一遍
        self.assertLess(len(asked), 2 * n)

    def test_in_flight_calls_carry_the_deadline_and_a_cut_call_is_skipped_not_an_error(self):
        seen = []

        def ask(prompt):
            dl = review_bench.ai_desk._TLS.deadline
            seen.append(dl)
            if len(seen) > 1:   # ai_desk.call 到点时抛的就是这个
                raise TimeoutError('已到本轮时长上限（timeout）')
            return oracle(self.probes)(prompt)
        import time as real_time
        before = real_time.time()
        code, out = run(['--json', '--workers', '1', '--only', 'odd-sum', '--budget', '600'], ask=ask)
        d = json.loads(out)
        self.assertTrue(all(before + 590 < dl <= real_time.time() + 600 for dl in seen))
        self.assertEqual((d['asked'], d['errors'], d['skipped']), (1, 0, len(seen) - 1))
        self.assertEqual((code, d['status']), (2, 'machine_error'))   # 其余的题一次都没问成
        code, out = run(['--json', '--workers', '1', '--only', 'odd-sum', '--budget', '0'], ask=lambda prompt: seen.append(
            review_bench.ai_desk._TLS.deadline) or oracle(self.probes)(prompt))
        self.assertIsNone(seen[-1])                                  # 不限时长就不设

    def test_nothing_asked_is_a_machine_problem(self):
        clock = [0.0]

        def tick():
            clock[0] += 100
            return clock[0]
        with unittest.mock.patch.object(review_bench, 'CLOCK', tick):
            code, out = run(['--json', '--workers', '1', '--budget', '1'], ask=lambda prompt: reply('ok'))
        d = json.loads(out)
        self.assertEqual((code, d['status'], d['asked']), (2, 'machine_error', 0))
        self.assertIn('--budget', d['message'])

    def test_many_failures_plus_a_cut_mention_both(self):
        clock, n = [0.0], len(self.probes)

        def boom(prompt):
            clock[0] += 10
            raise RuntimeError('HTTP 429')
        with unittest.mock.patch.object(review_bench, 'CLOCK', lambda: clock[0]):
            code, out = run(['--json', '--workers', '1', '--repeat', '2', '--budget', str(10 * n + 5)], ask=boom)
        d = json.loads(out)
        self.assertEqual((code, d['status']), (2, 'machine_error'))
        self.assertIn('没来得及问', d['message'])
        self.assertIn('HTTP 429', d['message'])

    def test_no_budget_asks_everything(self):
        code, out = run(['--json', '--budget', '0'], ask=oracle(self.probes))
        self.assertEqual(json.loads(out)['skipped'], 0)

    def test_out_file_is_written_as_results_come_in(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'bench.json'
            seen = []

            def ask(prompt):
                if path.exists():   # 第二次调用起，盘上已经有前面的结果
                    saved = json.loads(path.read_text(encoding='utf-8'))
                    seen.append((saved['status'], len(saved['results'])))
                return reply('problem', dict(OK, bounds=False))
            run(['--json', '--only', 'odd-sum', '--workers', '1', '--out', str(path)], ask=ask)
            final = json.loads(path.read_text(encoding='utf-8'))
        self.assertEqual(seen[0], ('partial', 0))       # 开跑前先试写了一份
        self.assertEqual(seen[1], ('partial', 1))
        self.assertNotEqual(final['status'], 'partial')
        self.assertFalse(Path(str(path) + '.tmp').exists())

    def test_partial_file_already_has_the_score(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'bench.json'
            snaps = []

            def ask(prompt):
                snaps.append(json.loads(path.read_text(encoding='utf-8')))
                return reply('ok')
            run(['--json', '--only', 'odd-sum', '--workers', '1', '--out', str(path)], ask=ask)
        self.assertEqual((snaps[-1]['status'], snaps[-1]['runs']), ('partial', len(snaps) - 1))
        self.assertIn('miss_rate', snaps[-1])

    def test_out_keeps_readback_note_and_unchecked_items_for_every_result(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'bench.json'
            run(['--json', '--only', 'eps-n', '--out', str(path)], ask=lambda prompt: reply('problem', dict(OK, quantifiers=False)))
            rows = json.loads(path.read_text(encoding='utf-8'))['results']
        for r in rows:   # 判对的也留：对照着才看得出判错的那条答的是不是这条题
            self.assertEqual((r['readback'], r['unchecked']), (READBACK, ['quantifiers']))
            self.assertTrue(r['note'])

    def test_records_which_model_answered(self):
        def ask(prompt):
            review_bench.ai_desk._TLS.last_call = dict(provider='peer', model='glm-test')
            return reply('problem', dict(OK, quantifiers=False))
        code, out = run(['--json', '--only', 'eps-n.swapped', '--workers', '1'], ask=ask)
        self.assertEqual(json.loads(out)['models'], {'glm-test': 1})

    def test_out_file_keeps_every_result(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'bench.json'
            run(['--json', '--out', str(path)], ask=oracle(self.probes))
            saved = json.loads(path.read_text(encoding='utf-8'))
        self.assertEqual(len(saved['results']), len(self.probes))


class ProductionPrompt(unittest.TestCase):
    """线上审核的提示词（ai_desk.review_prompt）在抽出 review_prompt_text 之后一个字都不能变。"""
    F = dict(id='A7', paper='doi:10.1/x', version='v2', skipped=[dict(label='Lemma 9', why='w' * 400), dict(label=None)])
    CLAIMS = [dict(id='A7.claim_1', form='A7', label='Theorem 1'), dict(id='A7.claim_3', form='A7', label=None)]

    def prompt(self, state, prefix='', f=None):
        ai = review_bench.ai_desk
        with unittest.mock.patch.object(ai, '_lean_statements', return_value='def claim_1 : Prop := True'), \
                unittest.mock.patch.object(ai, 'paper_source', return_value='\\begin{theorem}x\\end{theorem}'):
            return ai.review_prompt(f or self.F, self.CLAIMS, prefix=prefix, s=state)

    def state(self, **extra):
        claims = {c['id']: c for c in self.CLAIMS + [dict(id='A7.claim_2', form='A7', label=2), dict(id='A8.claim_1', form='A8', label='no')]}
        return dict(claims=claims, **extra)

    def expected(self, f=None):
        f = f or self.F
        ai = review_bench.ai_desk
        return ai.REVIEW_PROMPT.format(   # origin/main 重构前的那一段，原样抄在这里
            all_labels='Theorem 1; 2; None',
            skipped='; '.join(f'{k.get("label")} (reason: {str(k.get("why") or "")[:300]})' for k in f.get('skipped') or []) or 'none',
            checklist=', '.join(f'"{k}": true or false' for k in lean_desk.CHECKLIST), claims='claim_1, claim_3',
            items='\n'.join(f'- {k}: {v}' for k, v in lean_desk.CHECKLIST.items()), pid=f['paper'], version=f['version'],
            labels='claim_1 = Theorem 1; claim_3 = None', lean='def claim_1 : Prop := True',
            paper='\\begin{theorem}x\\end{theorem}')

    def test_unchanged_without_a_physical_model(self):
        self.assertEqual(self.prompt(self.state()), self.expected())
        self.assertEqual(self.prompt(self.state(models={'doi:10.1/x': '  '}), prefix='SECOND OPINION.\n'),
                         'SECOND OPINION.\n' + self.expected())
        bare = dict(self.F, skipped=[])
        self.assertEqual(self.prompt(self.state(), f=bare), self.expected(bare))
        self.assertIn('with reasons: none\n', self.prompt(self.state(), f=bare))

    def test_physical_model_papers_keep_their_prefix(self):
        text = self.prompt(self.state(models={'doi:10.1/x': '几何光学近似'}), prefix='SECOND OPINION.\n')
        self.assertTrue(text.startswith('SECOND OPINION.\nThis paper rests on a physical model (几何光学近似); Lean checks only'))
        self.assertIn('is not a faithful formalisation of a result', text)
        self.assertTrue(text.endswith(self.expected()))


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

    def test_usage_errors_exit_1_and_still_print_json(self):
        for argv in (['--json', '--repeat', 'abc'], ['--json', '--provider', 'nope'], ['--json', '--repeat', '0'],
                     ['--json', '--budget', '-5'], ['--json', '--out', '/no/such/dir/bench.json']):
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as e:
                review_bench.main(argv, ask=lambda prompt: reply('ok'))
            self.assertEqual(e.exception.code, 1, argv)
            d = json.loads(out.getvalue())
            self.assertEqual(d['status'], 'error')
            self.assertIn('--help', d['message'])

    def test_plain_output_states_the_limit(self):
        code, out = run([], ask=oracle(review_bench.load()))
        self.assertEqual(code, 0)
        self.assertIn('漏放（写偏的被判 ok）：0/', out)
        self.assertIn('不说明真实论文上不漏放', out)

    def test_compile_source_wraps_every_probe(self):
        probes = review_bench.load()
        src = review_bench.compile_source(probes)
        self.assertTrue(src.startswith('import Mathlib'))
        self.assertEqual(src.count('def claim_1 : Prop'), len(probes))


if __name__ == '__main__':
    unittest.main()
