"""从第一次领取到定稿。用临时审计台，不开真实 issue。"""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import ai_desk
import ci
import desk
import lean_desk as ld
import participant as agent
import test_lean_desk as old


class ReviewFirst(old.FlowBase):
    PACKAGE = REVIEW_FIRST = True

    def setUp(self):
        super().setUp()
        ci.save('tasks.json', [dict(id=f'2501.0000{i}', citations=i * 900, year=2026-i) for i in range(1, 6)])
        self.enterContext(mock.patch.object(ci, 'latest_version', return_value='v2'))
        self.enterContext(mock.patch.object(ai_desk, 'paper_source', return_value='Only this paper'))
        self.enterContext(mock.patch.object(ai_desk.maxlean_mcp, 'available', return_value=False))

    def request(self, user='bob', pid='2501.00002', n=42):
        with mock.patch.dict(os.environ, ISSUE_TITLE=f'claim {pid}', ISSUE_USER=user, ISSUE_NUMBER=str(n)):
            ci.claim()
        return json.loads(desk.RESULT.search((Path(self.tmp.name) / 'comment.md').read_text()).group(1))

    def seed(self):
        self.assertEqual(self.request('alice', '2501.00001', 9)['status'], 'ok')
        self.assertIn('形式化通过', self.act('formalise 2501.00001', old.ONE_SHOT_FORM, 'alice', 10))
        self.assertTrue(ld.state()['forms']['A10']['review_first'])

    def second(self):
        reply = self.request()
        self.assertEqual(reply['status'], 'review_required')
        self.assertEqual(len(reply['review']), 1)
        self.assertNotIn('2501.00002', ci.load('claims.json', {}))
        self.assertNotIn('∀', str(reply))
        self.assertEqual(self.request('BoB', '2501.00003')['review'], reply['review'])
        self.assertIn('第二版编号', self.act('second A10.claim_1', old.SECOND_1, 'bob', 15))
        self.assertEqual([r['kind'] for r in self.request()['review']], ['equiv'])
        # 另一个位置可独立接同篇第二条，不用等第一条证等价。
        with mock.patch.dict(os.environ, ISSUE_TITLE='claim batch', ISSUE_NUMBER='43', ISSUE_USER='bob',
                             ISSUE_BODY=json.dumps(dict(slots=[2], papers=['2501.00002']))):
            ci.claim()
        self.assertEqual(ci.load(ld.TURNS, {})['bob:2'], ['A10.claim_2'])
        self.assertIn('第二版编号', self.act('second A10.claim_2', old.SECOND, 'bob', 16))
        self.assertEqual([r['kind'] for r in self.request()['review']], ['equiv'])

    def test_review_first_no_hoarding_or_bypass(self):
        self.seed()
        self.assertIn('先领取', self.act('formalise 2501.00002', old.FORM, 'bob', 12))
        self.second()
        self.assertIn('先领取', self.act('formalise 2501.00003', old.FORM, 'bob', 17))
        self.assertIn('等价证明通过', self.act('equiv A10.claim_1 A10s1.claim_1', old.PROOF, 'bob', 18))
        self.act('equiv A10.claim_2 A10s2.claim_1', old.PROOF, 'bob', 19)
        # 复核完即重新检查，不授予跳过新复核的资格。
        self.request('carol', '2501.00003', 20)
        self.act('formalise 2501.00003', old.FORM, 'carol', 21)
        for i, body in [(1, old.SECOND_1), (2, old.SECOND)]:
            r = self.request(n=43+i)
            self.assertEqual(r['status'], 'review_required')
            self.assertEqual(r['review'][0]['claim'], f'A21.claim_{i}')
            self.assertIn('第二版编号', self.act(f'second A21.claim_{i}', body, 'bob', 50+i))
            self.assertIn('等价证明通过', self.act(f'equiv A21.claim_{i} A21s{i}.claim_1', old.PROOF, 'bob', 53+i))
        self.assertEqual(self.request()['status'], 'ok')
        self.assertFalse(ci.load(ld.TURNS, {}).get('bob'))
        self.assertEqual(self.request(n=60)['status'], 'ok')
        self.assertEqual(ci.load('claims.json', {})['2501.00002']['issue'], 42)
        self.assertEqual(self.request(pid='2501.00004')['reason'], 'finish_claim')
        self.assertIn('形式化通过', self.act('formalise 2501.00002', old.FORM, 'bob', 61))
        self.assertEqual(self.request(pid='2501.00004')['status'], 'ok')

    def test_review_after_equiv_both_readbacks_and_publication_gate(self):
        self.seed()
        self.second()
        self.assertEqual([f['id'] for f in ai_desk.todo(ld.state())[0]], ['A10'])
        self.act('equiv A10.claim_1 A10s1.claim_1', old.PROOF, 'bob', 17)
        s = ld.state()
        self.assertEqual(s['claims']['A10.claim_1']['status'], 'pending')
        self.assertEqual([f['id'] for f in ai_desk.todo(s)[0]], ['A10'])
        def review(n, complete=True):
            entry = dict(old.OK_REVIEW, note='印刷版第 3 页的原句')
            data = {f'claim_{n}': entry}
            if complete:
                data[f'peer_claim_{n}'] = entry
            ask = mock.Mock(return_value=json.dumps(dict(claims=data)))
            v = ai_desk.review('A10', None, s=s, ask=ask)
            prompt = ask.call_args.args[0]
            self.assertIn(f'peer_claim_{n}', prompt)
            self.assertIn('Only this paper', prompt)
            return v
        ld.apply_ai(s, review(1, False))
        self.assertEqual(s['claims']['A10.claim_1']['status'], 'pending')
        v = review(1)
        self.assertNotIn('claim_2', v['reviews'])
        ld.apply_ai(s, v)
        self.assertEqual(s['claims']['A10.claim_1']['status'], 'frozen')
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'pending')
        ld.save_state(s)
        self.act('equiv A10.claim_2 A10s2.claim_1', old.PROOF, 'bob', 18)
        s = ld.state()
        v = review(2)
        self.assertEqual(v['reviews']['claim_2']['pair']['issue'], 16)
        v['reviews']['claim_2']['pair']['issue'] = 17
        ld.apply_ai(s, v)
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'pending')
        ld.apply_ai(s, review(2))
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'refuted')
        self.assertTrue(ld.gate_pending(s['claims']['A10.claim_2']))
        ld.open_gate_reviews(s)
        self.assertTrue(s['claims']['A10.claim_2']['reports'][0]['auto'])
        ld.revoke_equiv(s, 'Sub.S18', '空洞证明')
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'pending')
        self.assertFalse(ld.pair_ready(s, s['claims']['A10.claim_2']))

    def test_no_assignee_timeout_blind_backup_never_single_review(self):
        self.seed()
        self.request()
        s = ld.state()
        s['forms']['A10']['at'] = '2026-01-02T00:00:00Z'
        self.assertEqual([c['id'] for c in ai_desk.todo(s)[1]], ['A10.claim_2'])  # 不抢正在写的第一条
        ld.apply_ai(s, dict(kind='second', claim='A10.claim_1', ok=True, source='def claim_1 : Prop := True'))
        self.assertNotIn('A10s1', s['forms'])
        ci.save(ld.DUTIES, {})
        reviews, seconds, *_ = ai_desk.todo(s)
        self.assertEqual((len(reviews), len(seconds)), (0, 2))
        self.assertEqual(ai_desk.todo(s, dict(legacy=0))[1], seconds)  # 清仓分流不影响新投稿超时兜底
        self.assertFalse(ld.duty_pool(s, {}))
        ld.apply_ai(s, dict(kind='review', form='A10', reviews={'claim_1': old.OK_REVIEW}))
        c = s['claims']['A10.claim_1']
        self.assertEqual(c['status'], 'pending')
        self.assertFalse(c['reviews'])
        for _ in range(3):
            ld.apply_ai(s, dict(kind='second', claim=c['id'], ok=False, errors=['Lean rejected']))
        self.assertIn(c, ld.duty_pool(s, {}))

    def test_parallel_review_waits_for_proof_then_reuses_both_readbacks(self):
        self.seed()
        self.second()
        s = ld.state()
        entry = dict(old.OK_REVIEW, note='印刷版第 3 页的原句')
        reply = {k: entry for k in ('claim_1', 'peer_claim_1', 'claim_2', 'peer_claim_2')}
        ask = mock.Mock(return_value=json.dumps(dict(claims=reply)))
        incoming = ai_desk.review('A10', None, s=s, ask=ask)
        ld.apply_ai(s, incoming)
        c = s['claims']['A10.claim_1']
        self.assertEqual((c['status'], c['reviews']), ('pending', []))
        self.assertIn('ai_pair', c)
        self.assertFalse(ai_desk.todo(s)[0])
        ld.save_state(s)
        self.act('equiv A10.claim_1 A10s1.claim_1', old.PROOF, 'bob', 17)
        s = ld.state()
        self.assertEqual(s['claims']['A10.claim_1']['status'], 'pending')
        v = ai_desk.review('A10', None, s=s, ask=ask)
        self.assertEqual(ask.call_count, 1)
        ld.apply_ai(s, v)
        self.assertEqual(s['claims']['A10.claim_1']['status'], 'frozen')
        self.assertNotIn('ai_pair', s['claims']['A10.claim_1'])
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'pending')
        s['forms']['A10s2']['issue'] += 100
        self.assertTrue(ai_desk.todo(s)[0])
        self.assertFalse(ld.cached_pair(s, s['claims']['A10.claim_2']))

    def test_new_source_invalidates_review_even_with_same_issue(self):
        self.seed()
        self.second()
        s = ld.state()
        c = s['claims']['A10.claim_1']
        entry = dict(old.OK_REVIEW, note='第 3 页原文')
        reply = json.dumps(dict(claims=dict(claim_1=entry, peer_claim_1=entry)))
        v = ai_desk.review('A10', None, s=s, ask=lambda _: reply)
        path = ld.lean_check.module_path('Audit.A10s1')
        original = path.read_text()
        try:
            path.write_text(original + '\n-- revised\n')
            ld.apply_ai(s, v)
            self.assertNotIn('ai_pair', c)
            self.assertEqual(c['reviews'], [])
            self.assertTrue(ld.pair_review_due(s, c))
        finally:
            path.write_text(original)

    def test_deferred_refutation_reuses_only_first_vote(self):
        self.seed()
        self.second()
        s = ld.state()
        c = s['claims']['A10.claim_1']
        entry = dict(old.OK_REVIEW, note='第 3 页原文')
        reply = json.dumps(dict(claims=dict(claim_1=entry, peer_claim_1=entry)))
        def first(prompt):
            ai_desk._TLS.last_call = dict(provider='deepseek', model='deepseek-test')
            return reply
        self.enterContext(mock.patch.object(ai_desk, '_attached_refutes', return_value={'claim_1'}))
        # 第二条交由下一轮，确保这轮只需处理一条。
        s['claims']['A10.claim_2']['status'] = 'disputed'
        fail = mock.Mock(side_effect=RuntimeError('HTTP 429'))
        ld.apply_ai(s, ai_desk.review('A10', None, s=s, ask=first, peer_ask=fail))
        self.assertIn('ai_first', c)
        self.assertFalse(ld.cached_pair(s, c))
        self.assertEqual(c['reviews'], [])
        ask = mock.Mock(side_effect=AssertionError('重复消耗首票'))
        peer = mock.Mock(return_value=reply)
        ld.apply_ai(s, ai_desk.review('A10', None, s=s, ask=ask, peer_ask=peer))
        ask.assert_not_called()
        peer.assert_called_once()
        self.assertNotIn('ai_first', c)
        self.assertTrue(ld.cached_pair(s, c))
        self.assertEqual(c['status'], 'pending')
        self.assertFalse(c['reviews'])

    def test_auto_miss_once_per_strategy_and_second(self):
        self.seed()
        self.second()
        s = ld.state()
        c = s['claims']['A10.claim_1']
        v = dict(kind='second', existing=True, claim=c['id'], input_key=ld.auto_equiv_key(s, c),
                 equiv=dict(auto_only=True, ok=False, errors=['not proved']))
        ld.apply_ai(s, dict(v, equiv=dict(auto_only=True, ok=False, errors=['HTTP 503'])))
        self.assertEqual(c['ai_equiv']['tries'], 0)
        self.assertIn(c, ai_desk.todo(s)[1])
        ld.apply_ai(s, v)
        ld.apply_ai(s, v)
        self.assertEqual(c['ai_equiv']['tries'], 1)
        self.assertNotIn(c, ai_desk.todo(s)[1])
        self.assertNotIn(c, ai_desk.todo(s)[5])
        with mock.patch.object(ld, 'AUTO_EQUIV_VERSION', 'next'):
            self.assertIn(c, ai_desk.todo(s)[1])
        s['forms']['A10s1']['issue'] += 100
        ld.apply_ai(s, v)
        self.assertIn(c, ai_desk.todo(s)[1])

    def test_expiry_reassigns_no_free_pass(self):
        self.seed()
        self.request()
        duties = ci.load(ld.DUTIES, {})
        for d in duties.values():
            d['at'] = '2026-01-01T00:00:00Z'
        ci.save(ld.DUTIES, duties)
        self.assertEqual(self.request(n=43)['status'], 'review_required')
        self.assertEqual(ci.load(ld.DUTIES, {})['A10.claim_1']['issue'], 43)
        self.assertNotIn('2501.00002', ci.load('claims.json', {}))

    def test_preexisting_backlog_not_reassigned(self):
        self.seed()
        s = ld.state()
        del s['forms']['A10']['review_first']
        ld.save_state(s)
        self.assertEqual(self.request()['status'], 'ok')
        self.assertFalse(ci.load(ld.DUTIES, {}))
        self.assertTrue(ld.duty_pool(s, {}))

    def test_only_original_matches_paper_return_for_revision(self):
        self.seed()
        self.second()
        self.act('equiv A10.claim_1 A10s1.claim_1', old.PROOF, 'bob', 17)
        s = ld.state()
        c = s['claims']['A10.claim_1']
        r = ai_desk.paired_verdict(s, c, dict(claims=dict(
            claim_1=dict(old.OK_REVIEW, note='第 1 页核对过定义'),
            peer_claim_1=dict(verdict='problem', note='漏掉量词'))))
        ld.apply_ai(s, dict(kind='review', form='A10', reviews=dict(claim_1=r)))
        self.assertEqual(c['status'], 'disputed')
        self.assertIn('漏掉量词', c['reviews'][0]['note'])
        self.assertFalse(ld.pair_review_due(s, c))
        self.assertTrue(ld.pair_review_due(s, s['claims']['A10.claim_2']))
        self.assertEqual(ld.review_due_forms(s), {'A10'})

    def test_plan_through_real_backend_with_restart_and_reranking(self):
        self.seed()
        self.enterContext(mock.patch.dict(os.environ, PAPER_DESK_HOME=self.tmp.name))
        self.enterContext(mock.patch.object(desk, 'me', return_value='bob'))
        results = {}
        def snapshot():
            return dict(ref='test', lean=ld.state(), duties=ci.load(ld.DUTIES, {}), turns=ci.load(ld.TURNS, {}),
                        leases=ci.load('claims.json', {}), tasks=ci.load('tasks.json', []), credits=[])
        def upload(task, lean, meta, model):
            n = 101 + len(results)
            if task['kind'] == 'claim':
                results[n] = self.request('bob', task['paper'], n)
            else:
                title = ' '.join(task[k] for k in ('kind', 'claim', 'other') if k in task)
                results[n] = json.loads(desk.RESULT.search(self.act(title, lean, 'bob', n)).group(1))
            return dict(status='pending', url=f'repo/issues/{n}')
        self.enterContext(mock.patch.object(agent, 'snapshot', snapshot))
        self.enterContext(mock.patch.object(agent, 'upload', upload))
        self.enterContext(mock.patch.object(agent, 'source', return_value='Lean module'))
        self.enterContext(mock.patch.object(agent, 'check', return_value=dict(ok=True)))
        self.enterContext(mock.patch.object(desk, 'result', side_effect=results.__getitem__))
        dispatch = agent.dispatch
        self.assertEqual(dispatch('next_task', count=100)['paper'], '2501.00005')
        self.assertEqual(results[101]['status'], 'review_required')
        self.assertNotIn('2501.00005', snapshot()['leases'])
        for i, code in enumerate((old.SECOND_1, old.PROOF, old.SECOND, old.PROOF)):
            if i == 2:
                self.assertEqual(dispatch('next_task')['kind'], 'claim')
            task = dispatch('next_task')
            self.assertEqual(task['kind'], 'equiv' if i % 2 else 'second')
            self.assertEqual('modules' in task, bool(i % 2))
            self.assertEqual(task['progress']['started'], 0)
            self.assertEqual(dispatch('submit', task_id=task['task_id'], lean=code)['status'], 'pending')
        # 原来榜首被其他人领走，按当前可领取的排名继续。
        ci.save('claims.json', {'2501.00005': dict(user='carol', at=ci.now(), status='claimed', issue=60)})
        self.assertEqual(dispatch('next_task')['paper'], '2501.00004')
        paper = dispatch('next_task')
        self.assertEqual((paper['kind'], paper['progress']['started']), ('formalise', 1))
        self.assertEqual(paper['progress']['completed'], 0)
        self.assertEqual(len(results), 7)

    def test_agent_uses_same_gate_and_no_original_during_blind_stage(self):
        self.seed()
        self.request()
        plan = agent.plan_for({}, paper='2501.00002')
        def snapshot():
            return dict(lean=ld.state(), duties=ci.load(ld.DUTIES, {}), turns=ci.load(ld.TURNS, {}),
                        leases=ci.load('claims.json', {}), tasks=ci.load('tasks.json', []), credits=[])
        task = agent.work(snapshot(), 'bob', plan)
        self.assertEqual(task['kind'], 'second')
        self.assertNotIn('modules', agent.describe(snapshot(), task))
        self.second()
        self.assertEqual(agent.work(snapshot(), 'bob', plan)['kind'], 'equiv')
        for i in (1, 2):
            self.act(f'equiv A10.claim_{i} A10s{i}.claim_1', old.PROOF, 'bob', 20+i)
        self.assertEqual(agent.work(snapshot(), 'bob', plan)['kind'], 'claim')
        self.assertEqual(agent.progress(snapshot(), 'bob', plan)['completed'], 0)


class Plan(unittest.TestCase):
    def setUp(self):
        self.tmp = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(mock.patch.dict(os.environ, PAPER_DESK_HOME=self.tmp))
        self.index = dict(lean=dict(forms={}, claims={}), leases={}, tasks=[
            dict(id='2501.00001', topic='ai', citations=10, year=2026),
            dict(id='2501.00002', topic='graph', citations=200, year=2022),
            dict(id='2501.00003', topic='ai', citations=1, spotlight='里程碑', year=2023)],
            credits=[], turns={}, duties={})
        self.enterContext(mock.patch.object(agent, 'snapshot', return_value=self.index))
        self.enterContext(mock.patch.object(desk, 'me', return_value='bob'))
        self.upload = self.enterContext(mock.patch.object(agent, 'upload', return_value=dict(status='pending', url='repo/issues/99')))
        self.result = self.enterContext(mock.patch.object(desk, 'result', return_value={'status': 'pending'}))

    def test_select_and_resume_100_without_reserving_100(self):
        dispatch = agent.dispatch
        self.assertEqual(dispatch('next_task', count=100, preview=True)['task']['paper'], '2501.00003')
        self.assertEqual(dispatch('next_task', order='latest', preview=True)['task']['paper'], '2501.00001')
        self.assertEqual(dispatch('next_task', topic='graph', preview=True)['task']['paper'], '2501.00002')
        self.assertEqual(dispatch('next_task', paper='2501.99999')['status'], 'unavailable')
        self.upload.assert_not_called()
        self.assertEqual(dispatch('next_task', count=100, start_new=True)['paper'], '2501.00003')
        self.assertEqual(dispatch('next_task')['issue'], 99)
        self.upload.assert_called_once()
        self.assertEqual(dispatch('next_task', start_new=True)['status'], 'error')
        self.index['leases']['2501.00003'] = dict(user='bob', at=ci.now(), status='claimed', issue=99, version='v2')
        self.result.return_value = dict(status='ok')
        task = dispatch('next_task')
        self.assertEqual((task['kind'], task['progress']['target']), ('formalise', 100))
        self.assertEqual(task['progress']['started'], 1)
        self.assertEqual(dispatch('submit', task_id='stale', lean='x')['status'], 'stale')
        with mock.patch.object(agent, 'check', return_value={'ok': True}) as check:
            args = dict(task_id=task['task_id'], lean='import Mathlib', meta={'claims': []})
            self.assertEqual(dispatch('lean_check', **args)['status'], 'ok')
            self.assertEqual(dispatch('submit', **args)['status'], 'pending')
            check.assert_called_once()
            self.assertEqual(dispatch('submit', **args)['status'], 'stale')
        self.assertEqual(self.upload.call_count, 2)

    def test_pending_not_completed_no_review_double_count(self):
        plan = agent.plan_for({}, count=100)
        plan['papers'].append('2501.00001')
        self.index['credits'] = [dict(kind='peer', user='bob', paper='2501.00001'),
                                 dict(kind='audit', user='bob', paper='2501.00002')]
        self.assertEqual(agent.progress(self.index, 'bob', plan)['completed'], 0)
        self.index['credits'].append(dict(kind='audit', user='bob', paper='2501.00001'))
        self.assertEqual(agent.progress(self.index, 'bob', plan)['completed'], 0)
        self.index['credits'][-1]['complete'] = True
        self.assertEqual(agent.progress(self.index, 'bob', plan)['completed'], 1)

    def test_other_lease_preview_and_confirmation_are_safe(self):
        self.index['leases']['2501.00002'] = dict(user='Bob', at=ci.now(), status='claimed', issue=99)
        r = agent.dispatch('next_task', paper='2501.00001')
        self.assertEqual(r['status'], 'blocked')
        self.assertEqual(r['paper'], '2501.00002')
        self.assertEqual(agent.dispatch('submit', preview=True)['status'], 'error')
        self.index['leases'].clear()
        self.assertEqual(agent.dispatch('next_task')['paper'], '2501.00001')
        self.result.return_value = dict(status='ok', kind='formalise')
        self.assertEqual(agent.dispatch('next_task')['status'], 'unknown')
        self.upload.assert_called_once()

    def test_all_skipped_never_counts_towards_goal(self):
        pid = '2501.00001'
        task = dict(kind='formalise', paper=pid)
        self.assertFalse(agent.check(self.index, task, '', dict(claims=[]))['ok'])
        meta = dict(claims=[], skipped=[dict(label='Lemma 1', why='Mathlib 缺定义')])
        self.assertTrue(agent.check(self.index, task, '', meta)['ok'])
        self.index['leases'][pid] = dict(user='bob', at=ci.now(), status='claimed', issue=11)
        r = agent.dispatch('next_task', paper=pid)
        self.assertEqual(agent.dispatch('submit', task_id=r['task_id'], lean='', meta=meta)['status'], 'pending')
        self.result.return_value = dict(status='ok', kind='formalise', all_skipped=True)
        self.index['leases'].clear()
        r = agent.dispatch('next_task')
        self.assertEqual(r['status'], 'unavailable')
        self.assertEqual(r['progress']['completed'], 0)
        self.assertEqual(r['progress']['skipped'], 1)
        self.upload.assert_called_once()
