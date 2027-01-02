"""分档观察的派单边界。所有检查均使用本地记录和替身，禁止联网。"""
import os
import json
from pathlib import Path
import subprocess
import sys
import time
import unittest
from unittest.mock import patch

import ai_desk as desk
import pirten


class ObserveQueue(unittest.TestCase):
    def setUp(self):
        sha = 'a' * 40
        scope = 'equiv:2401.00001:v2'
        env = dict(PIRTEN_OBSERVE_ONLY='1', PIRTEN_ENABLED=f'observe-coding:123:{sha}:{scope}',
                   PIRTEN_API_KEY='fixture', PIRTEN_PROJECT=scope, PIRTEN_SHARD='0',
                   PIRTEN_CHECKOUT=sha, PIRTEN_LEAN_TOOLS='1', PIRTEN_SLOTS='1',
                   PIRTEN_QUALITY=json.dumps(dict(run=123, checked=int(time.time()), passed=40, judged=42,
                                                  pending=0, cap=32, previous=1, clean=True, window=0)),
                   GITHUB_REPOSITORY_OWNER='owner', GITHUB_ACTOR='owner', GITHUB_SHA=sha,
                   GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_RUN_ATTEMPT='1',
                   GITHUB_RUN_NUMBER='123', GITHUB_REF='refs/heads/main')
        self.enter(patch.dict(os.environ, env, clear=True))
        self.enter(patch.object(desk, 'DEAD', set()))
        self.s = dict(forms={}, claims={})
        self.claims = []
        for i in range(1, 8):
            fid = f'A{i}'
            paper = '2401.00002' if i == 3 else '2401.00001'
            version = 'v1' if i == 4 else 'v2'
            cid = f'{fid}.claim_1'
            self.s['forms'][fid] = dict(paper=paper, version=version)
            self.s['forms'][fid+'s1'] = dict(second_of=cid, paper=paper, version=version)
            c = dict(id=cid, form=fid, paper=paper, status='proved')
            self.s['claims'][cid] = c
            self.claims.append(c)
        self.ids = [c['id'] for c in self.claims]
        self.enter(patch.object(desk.lean_desk, 'load_duties', return_value={self.ids[4]: {}}))
        self.enter(patch.object(desk.desk_equiv, 'eligible', side_effect=lambda s,c,d: c['id'] not in d))
        self.enter(patch.object(desk.lean_desk, 'independent_second', return_value=True))
        self.enter(patch.object(desk.lean_desk, 'equiv_retryable', side_effect=lambda s,c:c['id'] != self.ids[5]))
        self.enter(patch.object(desk, 'llm_equiv', return_value=True))
        self.enter(patch.object(desk.desk_draft, 'rows', return_value={self.ids[6]: {}}))
        self.enter(patch.object(desk, 'second_groups', return_value=[self.claims[:1], self.claims[1:]]))
        self.enter(patch.object(desk, 'usage', return_value=None))
        self.enter(patch.object(desk, 'call', side_effect=AssertionError('不得调用模型')))

    def enter(self, context):
        obj = context.__enter__()
        self.addCleanup(context.__exit__, None, None, None)
        return obj

    def selected(self):
        with pirten.coding_batch():
            return desk._observation_groups(self.s, self.claims, {})

    def test_only_same_paper_and_version_without_duties_or_drafts(self):
        self.assertEqual(self.selected(), [self.ids[:2]])
        with patch.object(desk.lean_desk, 'independent_second', return_value=False):
            self.assertEqual(self.selected(), [])
        with patch.object(desk, 'llm_equiv', return_value=False):
            self.assertEqual(self.selected(), [])
        with patch.object(desk, 'second_groups', return_value=[self.claims[:1]]):
            self.assertEqual(self.selected(), [])
        with patch.object(desk, 'second_groups', return_value=[[self.claims[0]]]*2):
            self.assertEqual(self.selected(), [])

    def test_wrong_actor_ref_checkout_retry_slot_or_scope_never_admitted(self):
        for k, v in dict(GITHUB_ACTOR='someone', GITHUB_REF='refs/heads/fork', PIRTEN_CHECKOUT='b'*40,
                         GITHUB_RUN_ATTEMPT='2', GITHUB_RUN_NUMBER='122', PIRTEN_API_KEY='',
                         PIRTEN_ENABLED='project', PIRTEN_SHARD='1', PIRTEN_LEAN_TOOLS='0',
                         PIRTEN_PROJECT='equiv:2401.00001:v2,equiv:2401.00002:v2').items():
            with self.subTest(k=k), patch.dict(os.environ, {k:v}):
                self.assertEqual(self.selected(), [])
        desk.DEAD.add('pirten')
        self.assertEqual(self.selected(), [])

    def setup_sweep(self):
        self.enter(patch.object(desk.lean_desk, 'state', return_value=self.s))
        self.enter(patch.object(desk.ci, 'load', return_value=[]))
        self.enter(patch.object(desk, 'resolve_limits', return_value=dict(second=8)))
        self.enter(patch.object(desk, 'todo', return_value=([], self.claims, [], [], [], [])))
        self.enter(patch.object(desk.lean_check, 'prewarm_lsp_pool'))
        self.enter(patch.object(desk.lean_desk, 'unvetted_equivs', side_effect=AssertionError('重复补查')))
        self.enter(patch.object(desk, 'screens', side_effect=AssertionError('重复初筛')))
        self.enter(patch.object(desk, 'hunt', side_effect=AssertionError('重复找反例')))
        return self.enter(patch.object(desk, 'equiv_batch', return_value=[]))

    def test_two_papers_keep_targets_separate_and_reject_incomplete_groups(self):
        eq = self.setup_sweep()
        extra = ',equiv:2401.00002:v2'
        os.environ['PIRTEN_SLOTS'] = '2'
        os.environ['PIRTEN_PROJECT'] += extra
        os.environ['PIRTEN_ENABLED'] += extra
        self.assertEqual(self.selected(), [])
        desk.sweep(None, lane='slow')
        eq.assert_not_called()
        self.claims[3]['paper'] = '2401.00002'
        for fid in ('A4', 'A4s1'):
            self.s['forms'][fid].update(paper='2401.00002', version='v2')
        groups = [self.ids[:2], self.ids[2:4]]
        self.assertEqual(self.selected(), groups)
        desk.sweep(None, lane='slow')
        self.assertCountEqual([call.args[1] for call in eq.call_args_list], groups)

    def test_one_paper_no_daily_work(self):
        eq = self.setup_sweep()
        data = desk.sweep(None, lane='slow')
        self.assertEqual(eq.call_count, 1)
        self.assertEqual(eq.call_args.args[1], self.ids[:2])
        self.assertEqual(data['results'], [])
        for bad in [dict(lane='fast'), dict(lane='all'), dict(lane='slow', shards=2)]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                desk.sweep(None, **bad)
        with patch.dict(os.environ, {'PIRTEN_CHECKOUT':'b'*40}):
            self.assertEqual(desk.sweep(None, lane='slow')['results'], [])
        self.assertEqual(eq.call_count, 1)

    def test_recovery_only_for_own_one_time_observation(self):
        approval = os.environ['PIRTEN_ENABLED'].replace('observe-coding:', 'observe-recovery:')
        q = dict(json.loads(os.environ['PIRTEN_QUALITY']), passed=2, judged=61, cap=2, trial=approval, last_passed_run=121,
                 last_passed_channel='recovery')
        os.environ.update(PIRTEN_ENABLED=approval, PIRTEN_QUALITY=json.dumps(q),
                          PIRTEN_TRIAL='1', PIRTEN_RECOVERY='1')
        self.assertEqual(pirten.dispatch_mode(), 'observe')
        for change in [dict(PIRTEN_OBSERVE_ONLY='0'), dict(PIRTEN_TRIAL='0'),
                       dict(PIRTEN_SLOTS='2'), dict(GITHUB_RUN_ATTEMPT='2'),
                       dict(GITHUB_ACTOR='someone'), dict(PIRTEN_RECOVERY='0'),
                       dict(PIRTEN_ENABLED='project'), dict(PIRTEN_RECOVERY='true'),
                       dict(PIRTEN_PROJECT='equiv:2401.00007:v2'),
                       dict(PIRTEN_PROJECT=os.environ['PIRTEN_PROJECT'] + ',equiv:2401.00003:v1')]:
            with self.subTest(change=change), patch.dict(os.environ, change):
                self.assertEqual(pirten.dispatch_mode(), '')
        for change in [dict(clean=False), dict(previous=0), dict(cap=0), dict(window=50),
                       dict(checked=0), dict(pending=1), dict(run=125), dict(passed=0),
                       dict(passed=21, judged=23), dict(trial=approval+'1')]:
            with self.subTest(change=change), patch.dict(os.environ, PIRTEN_QUALITY=json.dumps(dict(q, **change))):
                self.assertEqual(pirten.dispatch_mode(), '')
        normal = approval.replace('observe-recovery:', 'observe-coding:')
        for flag in ['0', '1']:
            with patch.dict(os.environ, PIRTEN_ENABLED=normal, PIRTEN_RECOVERY=flag,
                            PIRTEN_QUALITY=json.dumps(dict(q, trial=normal))):
                self.assertEqual(pirten.dispatch_mode(), '')

    def test_recovery_requires_a_prior_pass_for_the_selected_channel(self):
        for channel, passed, judged, cap in [('coding', 21, 24, 8), ('recovery', 2, 61, 2)]:
            auth = os.environ['PIRTEN_ENABLED'].replace('observe-coding:', f'observe-{channel}:')
            q = dict(json.loads(os.environ['PIRTEN_QUALITY']), passed=passed, judged=judged,
                     cap=cap, trial=auth)
            with patch.dict(os.environ, PIRTEN_ENABLED=auth, PIRTEN_TRIAL='1',
                            PIRTEN_RECOVERY=str(int(channel == 'recovery'))):
                os.environ['PIRTEN_QUALITY'] = json.dumps(q)
                self.assertEqual(pirten.dispatch_mode(), '')
                q.update(last_passed_run=119, last_passed_channel=channel)
                os.environ['PIRTEN_QUALITY'] = json.dumps(q)
                self.assertEqual(pirten.dispatch_mode(), 'observe')
                for change in [dict(last_passed_run=x) for x in (True, '119', 0, 123, 124)] + [
                        dict(window=50), dict(pending=1), dict(cap=33), dict(clean=False),
                        dict(previous=2), dict(checked=0), dict(passed=21, judged=23)]:
                    with self.subTest(channel=channel, change=change):
                        os.environ['PIRTEN_QUALITY'] = json.dumps(dict(q, **change))
                        self.assertEqual(pirten.dispatch_mode(), '')

    def test_restart_after_confirmed_429_is_one_shot_and_fail_closed(self):
        cutoff = int(time.time()) - 3600
        q = dict(json.loads(os.environ['PIRTEN_QUALITY']), passed=21, judged=25, cap=4,
                 clean=False, trial=os.environ['PIRTEN_ENABLED'], reviewed_429=cutoff,
                 failed_run=120, cooldown_clear=True)
        row = dict(calls={'pirten_cli_started': 1}, fails={'pirten': {'HTTP 429 限流': 1}},
                   pirten_cli_peak=1, pirten_retry_at=cutoff)
        os.environ.update(PIRTEN_TRIAL='1', PIRTEN_QUALITY=json.dumps(q))
        with patch.object(Path, 'read_text', return_value=json.dumps([row, dict(calls={})])):
            self.assertEqual(pirten.dispatch_mode(), 'observe')
            for change in [dict(clean=True), dict(pending=1), dict(cooldown_clear=False),
                           dict(reviewed_429=cutoff+1), dict(reviewed_429=q['checked']),
                           dict(failed_run=123), dict(failed_run=True), dict(previous=2),
                           dict(last_passed_run=121), dict(checked=0), dict(passed=24)]:
                with self.subTest(change=change), patch.dict(os.environ, PIRTEN_QUALITY=json.dumps(dict(q, **change))):
                    self.assertEqual(pirten.dispatch_mode(), '')
            for change in [dict(PIRTEN_RECOVERY='1'), dict(PIRTEN_SLOTS='2'),
                           dict(GITHUB_RUN_ATTEMPT='2'), dict(PIRTEN_TRIAL='0')]:
                with patch.dict(os.environ, change):
                    self.assertEqual(pirten.dispatch_mode(), '')
        for history in [[], [dict(row, pirten_cli_peak=2)], [dict(row, fails={})],
                        [row, dict(calls={'pirten': 1})], [dict(row, pirten_retry_at=cutoff+10000)]]:
            with patch.object(Path, 'read_text', return_value=json.dumps(history)):
                self.assertEqual(pirten.dispatch_mode(), '')

    def test_workflow_verifies_the_same_coding_key_before_observing(self):
        raw = (Path(__file__).resolve().parents[1] / '.github/workflows/desk-ai-slow.yml').read_text()
        self.assertIn('PIRTEN_OBSERVE_ONLY:', raw)
        self.assertIn('desk-ai-slow-observe', raw)
        self.assertIn("github.actor == github.repository_owner", raw)
        self.assertIn("PIRTEN_CHECKOUT=$(git rev-parse HEAD)", raw)
        self.assertNotIn('secrets.PIRTEN_API_KEY', raw)
        self.assertIn("format('observe-coding:{0}:{1}:{2}'", raw)
        gate = raw.split('id: pirten_binding', 1)[1].split('      - ', 1)[0]
        self.assertIn("if: steps.pirten_gate.outputs.mode == 'observe'", gate)
        key = "secrets[inputs.pirten_recovery && 'PIRTEN_API_KEY' || 'PIRTEN_CODING_KEY']"
        mask = "secrets[inputs.pirten_recovery && 'PIRTEN_RECOVERY_CHECK' || 'PIRTEN_CODING_CHECK']"
        self.assertIn('PIRTEN_CODING_KEY: ${{ ' + key + ' }}', gate)
        self.assertIn('PIRTEN_CODING_CHECK: ${{ ' + mask + ' }}', gate)
        self.assertEqual(raw.count(key), 2)
        self.assertEqual(raw.count(mask), 1)
        self.assertEqual(raw.count("PIRTEN_RECOVERY: ${{ inputs.pirten_recovery && '1' || '0' }}"), 2)
        self.assertIn("!inputs.pirten_trial && !inputs.pirten_recovery", raw)
        self.assertIn("inputs.pirten_recovery && inputs.pirten_trial && vars.PIRTEN_ENABLED == format('observe-recovery:", raw)
        self.assertNotIn('PIRTEN_RECOVERY_CHECK', raw.split('      - name: sweep', 1)[1])
        self.assertIn('python3 -I tools/pirten_binding.py', gate)
        self.assertNotIn('continue-on-error', gate)
        self.assertLess(raw.index('id: pirten_binding'), raw.index('Install Codex for Pirten'))
        sweep = raw.split('PIRTEN_API_KEY: >-', 1)[1].split('PIRTEN_OBSERVE_ONLY:', 1)[0]
        self.assertIn("steps.pirten_gate.outputs.mode == 'observe' && steps.pirten_binding.outcome == 'success'", sweep)
        self.assertIn("&& " + key + " || '' }}", sweep)
        self.assertNotIn('PIRTEN_CODING_CHECK', raw.split('      - name: sweep', 1)[1])
        for key in ('STEP_API_KEY','FREE_API_KEY','BACKUP_API_KEY'):
            self.assertIn('!inputs.pirten_observe && secrets.'+key, raw)
        self.assertIn("!inputs.pirten_observe && steps.pirten_gate.outputs.mode == 'project'", raw)
        self.assertIn("steps.pirten.outcome == 'success'", raw)


class CodingKeyBinding(unittest.TestCase):
    def test_binding_never_calls_the_provider_or_prints_key_material(self):
        script = Path(__file__).with_name('pirten_binding.py')
        key = 'sample' + 'only-a-local-fixture' + 'unit'
        mask = 'sample...unit'
        for actual, expected, ok in [
            (key, mask, True), ('', mask, False), (key, '', False),
            (key, key, False), (mask, mask, False), (key + '\n', mask, False),
            (key, mask.upper(), False), (key, 'sample***unit', False),
            ('wrong-' + key[6:], mask, False), (key[:-4] + 'test', mask, False),
        ]:
            with self.subTest(ok=ok):
                env = dict(PIRTEN_CODING_KEY=actual, PIRTEN_CODING_CHECK=expected,
                           PIRTEN_API_KEY=key)
                r = subprocess.run([sys.executable, '-I', str(script)], env=env,
                                   text=True, capture_output=True, timeout=10)
                self.assertEqual(r.stderr, '')
                self.assertEqual(r.returncode, 0 if ok else 1)
                self.assertIs(json.loads(r.stdout)['ok'], ok)
                self.assertNotIn('sample', r.stdout)
                self.assertNotIn('unit', r.stdout)
                self.assertNotIn('fixture', r.stdout)
