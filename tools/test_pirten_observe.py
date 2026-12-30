"""单篇观察的派单边界。所有检查均使用本地记录和替身，禁止联网。"""
import os
from pathlib import Path
import unittest
from unittest.mock import patch

import ai_desk as desk
import pirten


class ObserveQueue(unittest.TestCase):
    def setUp(self):
        sha = 'a' * 40
        scope = 'equiv:2401.00001:v2'
        env = dict(PIRTEN_OBSERVE_ONLY='1', PIRTEN_ENABLED=f'observe:123:{sha}:{scope}',
                   PIRTEN_API_KEY='fixture', PIRTEN_PROJECT=scope, PIRTEN_SHARD='0',
                   PIRTEN_CHECKOUT=sha, PIRTEN_LEAN_TOOLS='1', PIRTEN_SLOTS='1',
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
            return desk._observation_ids(self.s, self.claims, {})

    def test_only_same_paper_and_version_without_duties_or_drafts(self):
        self.assertEqual(self.selected(), self.ids[:2])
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

    def test_one_paper_no_daily_work(self):
        self.enter(patch.object(desk.lean_desk, 'state', return_value=self.s))
        self.enter(patch.object(desk.ci, 'load', return_value=[]))
        self.enter(patch.object(desk, 'resolve_limits', return_value=dict(second=8)))
        self.enter(patch.object(desk, 'todo', return_value=([], self.claims, [], [], [], [])))
        self.enter(patch.object(desk.lean_check, 'prewarm_lsp_pool'))
        self.enter(patch.object(desk.lean_desk, 'unvetted_equivs', side_effect=AssertionError('重复补查')))
        self.enter(patch.object(desk, 'screens', side_effect=AssertionError('重复初筛')))
        self.enter(patch.object(desk, 'hunt', side_effect=AssertionError('重复找反例')))
        eq = self.enter(patch.object(desk, 'equiv_batch', return_value=[]))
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

    def test_workflow_keeps_credentials_separate(self):
        raw = (Path(__file__).resolve().parents[1] / '.github/workflows/desk-ai-slow.yml').read_text()
        self.assertIn('PIRTEN_OBSERVE_ONLY:', raw)
        self.assertIn('desk-ai-slow-observe', raw)
        self.assertIn("github.actor == github.repository_owner", raw)
        self.assertIn("PIRTEN_CHECKOUT=$(git rev-parse HEAD)", raw)
        self.assertIn("steps.pirten_gate.outputs.mode == 'observe' && secrets.PIRTEN_API_KEY", raw)
        for key in ('STEP_API_KEY','FREE_API_KEY','BACKUP_API_KEY'):
            self.assertIn('!inputs.pirten_observe && secrets.'+key, raw)
        self.assertIn("!inputs.pirten_observe && steps.pirten_gate.outputs.mode == 'project'", raw)
        self.assertIn("steps.pirten.outcome == 'success'", raw)
