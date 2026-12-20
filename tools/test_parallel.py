"""同一 GitHub 账号的 50 个并发请求。临时后端真实派工，拦截 GitHub 写入和 Lean 编译。"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import threading
import unittest
from unittest import mock

import ci
import claim_batch
import desk
import lean_desk as ld
import participant as agent
import test_lean_desk as old


def simultaneous(n, call):
    barrier = threading.Barrier(n, timeout=20)
    def run(i):
        barrier.wait()
        return call(i)
    with ThreadPoolExecutor(max_workers=n) as pool:
        return list(pool.map(run, range(n)))


class Parallel(old.FlowBase):
    PACKAGE = REVIEW_FIRST = True

    def setUp(self):
        super().setUp()
        self.enterContext(mock.patch.dict(os.environ, PAPER_DESK_HOME=self.tmp.name, DESK_NO_ARXIV='1'))
        self.enterContext(mock.patch.object(desk, 'me', return_value='bob'))
        self.enterContext(mock.patch.object(agent, 'source', return_value='Lean module'))
        self.enterContext(mock.patch.object(agent, 'snapshot', side_effect=lambda: self.index))
        self.enterContext(mock.patch.object(agent, 'upload', side_effect=self.upload))
        self.enterContext(mock.patch.object(agent, 'check', return_value={'ok': True}))
        self.results = {}
        self.poll = self.enterContext(mock.patch.object(desk, 'result', side_effect=self.results.__getitem__))
        self.lock = threading.Lock()
        self.sent = []
        self.tasks = [dict(id=f'2501.{i:05}', topic='graph', citations=100*i, year=2026) for i in range(1, 121)]
        ci.save('tasks.json', self.tasks)
        self.seed(20, size=1)

    def seed(self, papers, size=2):
        s = {'forms': {}, 'claims': {}}
        for n in range(papers + 2):
            pid, fid = f'2401.{n:05}', f'A{100+n}'
            author = 'Bob' if n == papers else 'alice'
            s['forms'][fid] = dict(id=fid, user=author, paper=pid, issue=100+n, at=ci.now(), version='v2',
                                   skipped=[], package=True, review_first=n != papers+1)
            for k in range(1, size+1):
                cid = f'{fid}.claim_{k}'
                s['claims'][cid] = dict(id=cid, form=fid, paper=pid, user=author, label=f'Lemma {k}',
                                         original='never show this', plain='', status='pending', reviews=[],
                                         equiv=[], reports=[], result=None)
        ld.save_state(s)
        self.refresh()

    def refresh(self):
        self.index = dict(ref='local', lean=ld.state(), leases=ci.load('claims.json', {}),
                          receipts=ci.load(claim_batch.RECEIPTS, {}),
                          duties=ld.load_duties(ld.state()), turns=ci.load(ld.TURNS, {}), tasks=self.tasks, credits=[])

    def batch(self, n, body, user='bob'):
        with mock.patch.dict(os.environ, ISSUE_TITLE='claim batch', ISSUE_BODY=json.dumps(body),
                             ISSUE_USER=user, ISSUE_NUMBER=str(n)):
            ci.claim()
        result = json.loads(desk.RESULT.search((Path(self.tmp.name) / 'comment.md').read_text()).group(1))
        self.refresh()
        return result

    def upload(self, task, lean, meta, model):
        with self.lock:
            n = 1001 + len(self.sent)
            self.sent.append(task)
            if task['kind'] == 'batch':
                self.results[n] = self.batch(n, task)
            else:
                self.results[n] = dict(status='pending')
            return dict(status='pending', url=f'mock/issues/{n}')

    def start(self, workers=50, count=100):
        pending = agent.dispatch('next_task', parallelism=workers, count=count)
        self.assertEqual(pending['status'], 'pending', str(pending)[:300])
        return pending

    def test_50_agents_20_reviews_30_claims_and_one_checkout_each(self):
        self.assertEqual(agent.dispatch('next_task', count=100, parallelism=50, preview=True)['status'], 'preview')
        self.assertFalse(self.sent)
        self.start()
        rows = simultaneous(50, lambda _: agent.dispatch('next_task'))
        self.assertEqual(Counter(r['status'] for r in rows), {'ready': 50}, str(rows[0])[:200])
        self.assertEqual(Counter(r['kind'] for r in rows), {'second': 20, 'formalise': 30})
        self.assertEqual(len({r['paper'] for r in rows}), 50)
        self.assertEqual(len({r['task_id'] for r in rows}), 50)
        self.assertEqual(len({r['worker'] for r in rows}), 50)
        self.assertEqual(len(self.sent), 1)
        self.poll.assert_called_once()
        self.assertEqual(set(self.index['leases']), {t['id'] for t in self.tasks[-30:]})
        self.assertEqual(len(self.index['duties']), 20)
        self.assertEqual(agent.dispatch('next_task')['status'], 'waiting')
        for r in rows:
            self.assertEqual(r['progress']['started'], 30)
            if r['kind'] == 'second':
                self.assertNotIn('modules', r)
                self.assertNotIn('never show this', str(r))
                self.assertEqual(r['remaining'], 1)
                self.assertNotIn(r['paper'], ['2401.00020', '2401.00021'])
        # 同一轮后端重放仍返回原任务。另一台机器用相同用户重领不会派出第二份。
        self.assertEqual(self.batch(1001, self.sent[0])['assignments'], self.results[1001]['assignments'])
        self.assertEqual(self.batch(1002, self.sent[0], user='BOB')['occupied'], list(range(1, 51)))
        self.assertEqual(len(self.index['leases']), 30)
        other = self.batch(1003, self.sent[0], user='carol')['assignments']
        self.assertTrue({r['paper'] for r in rows}.isdisjoint(a['paper'] for a in other))

    def test_unspecified_worker_does_not_repeat_even_in_single_mode(self):
        with mock.patch.dict(os.environ, ISSUE_TITLE='claim 2501.00001', ISSUE_USER='bob', ISSUE_NUMBER='102'):
            ci.claim()
        self.refresh()
        rows = simultaneous(50, lambda _: agent.dispatch('next_task'))
        self.assertEqual(Counter(r['status'] for r in rows), {'ready': 1, 'waiting': 49})
        task = next(r for r in rows if r['status'] == 'ready')
        self.assertEqual(agent.dispatch('next_task', worker=1)['task_id'], task['task_id'])

    def test_simultaneous_start_uses_one_request(self):
        rows = simultaneous(50, lambda _: agent.dispatch('next_task', parallelism=50, count=100))
        self.assertLessEqual({r['status'] for r in rows}, {'pending', 'ready'})
        ready = [r for r in rows if r['status'] == 'ready']
        ready.extend(agent.dispatch('next_task') for _ in range(50 - len(ready)))
        self.assertEqual(len({r['paper'] for r in ready}), 50)
        self.assertEqual(len(self.sent), 1)

    def test_117_claims_in_one_paper_with_50_agents(self):
        self.seed(1, size=117)
        self.start()
        seen = set()
        for wave, expected in enumerate((50, 50, 17)):
            rows = simultaneous(50, lambda i: agent.dispatch('next_task', worker=i+1))
            # 先等领取请求都返回。实际客户端按 retry_after 轮询，不在后端写入期间忙等。
            waiting = [w for w, r in enumerate(rows) if r['status'] == 'pending']
            if waiting:
                retry = simultaneous(len(waiting), lambda i: agent.dispatch('next_task', worker=waiting[i]+1))
                for w, result in zip(waiting, retry):
                    rows[w] = result
            self.assertEqual(len(self.sent), wave+1)
            self.assertTrue(all(r['status'] == 'ready' for r in rows), Counter(r['status'] for r in rows))
            duties = [r for r in rows if r['kind'] == 'second']
            self.assertEqual(len(duties), expected)
            self.assertEqual(len(set(r['paper'] for r in rows if r['kind'] == 'formalise')), 50-expected)
            self.assertEqual(len({r['task_id'] for r in rows}), 50)
            self.assertEqual({r['paper'] for r in duties}, {'2401.00000'})
            self.assertTrue(all('modules' not in r for r in duties))
            s = ld.state()
            for r in duties:
                cid = r['claim']
                self.assertNotIn(cid, seen)
                seen.add(cid)
                sid = ld.second_id(cid)
                bid = sid + '.claim_1'
                # 模拟这一条盲写和等价已验收，保留真实的调度、任务号和回执。
                s['forms'][sid] = dict(id=sid, user='bob', paper=r['paper'], second_of=cid,
                                       issue=3000+len(seen), at=ci.now(), skipped=[])
                s['claims'][bid] = dict(id=bid, form=sid, paper=r['paper'], user='bob', status='second',
                                        label=r['label'], reports=[], result=None, reviews=[], equiv=[dict(other=cid, user='bob')])
                s['claims'][cid]['equiv'] = [dict(other=bid, user='bob')]
            ld.save_state(s)
            self.refresh()
        self.assertEqual(len(seen), 117)
        self.assertEqual(len(self.index['leases']), 33)

    def test_equiv_shows_one_claim_without_sibling_or_comments(self):
        txt = ('import Mathlib\nnamespace Audit.A1\n-- unrelated secret\n'
               'def value : Nat := 3\ndef claim_1 : Prop := value = 3\n'
               'def claim_2 : Prop := value = 9\nend Audit.A1\n')
        with mock.patch.object(agent, 'source', return_value=txt):
            out = agent.equiv_source('test', 'A1.claim_1')
        self.assertIn('def claim_1', out)
        self.assertIn('def value', out)
        self.assertNotIn('claim_2', out)
        self.assertNotIn('secret', out)

    def test_same_git_revision_until_new_receipt_arrives(self):
        plan = dict(jobs={}, batch=dict(kind='claim', issue=99, slots=[1], papers=['2501.00001']))
        self.index['ref'] = 'a' * 40
        with mock.patch.object(agent, 'load_index', return_value=self.index) as cached:
            agent.shared_index(plan)
            agent.shared_index(plan)
            cached.assert_called_once_with('a' * 40)
            agent.settle(plan, None, {99: dict(status='ok', kind='claim', assignments=[
                dict(slot=1, paper='2401.00001', issue=99, kind='review', claim='A101.claim_1')])})
            self.assertNotIn('head', plan)
            self.index['ref'] = 'b' * 40
            self.assertEqual(agent.shared_index(plan)['ref'], 'b' * 40)
            self.assertEqual(agent.snapshot.call_count, 2)

    def test_another_device_does_not_take_over_an_active_paper(self):
        self.start(workers=2)
        self.assertEqual(agent.dispatch('next_task')['kind'], 'second')
        with mock.patch.dict(os.environ, PAPER_DESK_HOME=os.path.join(self.tmp.name, 'other')):
            self.assertEqual(agent.dispatch('next_task')['status'], 'blocked')
            self.assertEqual(agent.dispatch('next_task', parallelism=2, count=100, start_new=True)['status'], 'pending')
            reply = agent.dispatch('next_task')
            self.assertEqual((reply['status'], reply['next']), ('blocked', ''))
        self.assertEqual(len(self.sent), 2)

    def test_late_submit_cannot_replace_a_reassigned_task(self):
        self.seed(0)
        self.start(workers=2, count=1)
        first = agent.dispatch('next_task')
        args = dict(task_id=first['task_id'], lean='ok')
        self.assertEqual(agent.dispatch('submit', **args, model='bad id')['status'], 'need_model')
        self.assertEqual(agent.dispatch('next_task', worker=1)['task_id'], first['task_id'])
        ci.save('claims.json', {})
        self.refresh()
        with mock.patch.object(desk, 'now', return_value=first['until']):
            self.assertEqual(agent.dispatch('next_task')['status'], 'pending')
        new = agent.dispatch('next_task')
        self.assertEqual(first['paper'], new['paper'])
        self.assertNotEqual(first['task_id'], new['task_id'])
        self.assertEqual(agent.dispatch('submit', **args)['status'], 'stale')
        self.assertEqual(len(self.sent), 2)

    def test_named_target_cannot_be_silently_swapped_and_quality_gate_is_respected(self):
        self.seed(0)
        pid = self.tasks[0]['id']
        with mock.patch.object(ci, 'quality_gate', return_value='先补证明'):
            self.assertEqual(agent.dispatch('next_task', paper=pid, parallelism=50)['status'], 'pending')
            answer = agent.dispatch('next_task')
            self.assertEqual(answer['status'], 'blocked')
            self.assertIn('先补证明', answer['message'])
        self.assertEqual(self.sent[0]['papers'], [pid])
        self.assertFalse(self.index['leases'])
        self.assertEqual(agent.dispatch('next_task')['status'], 'pending')
        with mock.patch.dict(os.environ, PAPER_DESK_HOME=os.path.join(self.tmp.name, 'other')):
            self.assertEqual(agent.dispatch('next_task', paper=pid)['status'], 'blocked')
        self.assertEqual(agent.dispatch('next_task')['paper'], pid)
        self.assertEqual(list(self.index['leases']), [pid])

    def test_50_reviews_and_independent_receipts(self):
        self.seed(50, size=1)
        self.start()
        rows = simultaneous(50, lambda i: agent.dispatch('next_task', worker=i+1))
        self.assertEqual(Counter(r.get('kind') for r in rows), {'second': 50})
        self.assertFalse(self.index['leases'])
        self.assertEqual(len(set(r['paper'] for r in rows)), 50)
        args = dict(task_id=rows[0]['task_id'], lean='import Mathlib')
        answers = simultaneous(50, lambda _: agent.dispatch('submit', **args))
        self.assertEqual(Counter(r['status'] for r in answers), {'pending': 1, 'stale': 49})
        self.assertEqual(len(self.sent), 2)
        self.assertEqual(agent.dispatch('next_task', worker=1)['issue'], 1002)
        self.assertEqual(agent.dispatch('next_task', worker=2)['task_id'], rows[1]['task_id'])
        self.assertEqual(agent.dispatch('submit', task_id=rows[1]['task_id'], lean='x')['issue'], 1003)
        self.results[1003] = dict(kind='second', status='fail', errors=['bad Lean'])
        self.assertEqual(agent.dispatch('next_task', worker=2)['status'], 'fail')
        self.assertEqual(agent.dispatch('next_task')['status'], 'waiting')
        self.assertEqual(agent.dispatch('next_task', worker=2)['task_id'], rows[1]['task_id'])
        self.assertEqual(agent.dispatch('next_task', worker=1)['issue'], 1002)
        self.assertEqual(agent.dispatch('next_task', start_new=True)['status'], 'error')

    def test_all_50_empty_slots_can_claim_and_submit_concurrently(self):
        self.seed(0)
        self.start(count=50)
        rows = simultaneous(50, lambda _: agent.dispatch('next_task'))
        self.assertEqual(len(self.index['leases']), 50)
        self.assertEqual(len(set(r['paper'] for r in rows)), 50)
        self.assertTrue(all(r['kind'] == 'formalise' for r in rows))
        results = simultaneous(50, lambda i: agent.dispatch('submit', task_id=rows[i]['task_id'], lean='ok'))
        self.assertEqual(Counter(r['status'] for r in results), {'pending': 50})
        self.assertEqual(len({r['issue'] for r in results}), 50)
        self.assertEqual(len({r['paper'] for r in results}), 50)
        self.assertEqual(len(self.sent), 51)

    def test_one_agent_finishes_review_other_agents_keep_their_tasks(self):
        self.seed(4, size=1)
        self.start(workers=2, count=5)
        first = agent.dispatch('next_task', worker=1)
        other = agent.dispatch('next_task', worker=2)
        for body in (old.SECOND_1, old.PROOF):
            r = agent.dispatch('submit', task_id=first['task_id'], lean='x')
            n = r['issue']
            title = ' '.join(first[k] for k in ('kind', 'claim', 'other') if k in first)
            res = self.act(title, body, 'bob', n)
            self.results[n] = json.loads(desk.RESULT.search(res).group(1))
            self.assertEqual(self.results[n]['status'], 'ok', res[:200])
            self.refresh()
            first = agent.dispatch('next_task', worker=1)
            if body == old.SECOND_1:
                self.assertEqual(first['kind'], 'equiv')  # 不等其他人盲写
        self.assertEqual(first['kind'], 'batch')
        self.assertEqual(self.sent[-1]['slots'], [1])
        self.assertEqual(agent.dispatch('next_task', worker=1)['kind'], 'second')
        self.assertEqual(agent.dispatch('next_task', worker=2)['task_id'], other['task_id'])
        self.assertFalse(self.index['leases'])

    def test_validation_and_target(self):
        for slots in ([1, 1], [0], [51], ['2'], [False]):
            self.assertEqual(self.batch(34, dict(slots=slots, papers=['2501.00001']))['status'], 'rejected')
        self.assertEqual(agent.dispatch('next_task', count=100, parallelism=51)['status'], 'error')
        self.assertFalse(self.index['leases'])
        self.seed(0)
        self.start(count=3)
        self.assertEqual(len(self.index['leases']), 3)
        self.assertEqual(self.sent[0]['limit'], 3)
        for _ in range(3):
            self.assertEqual(agent.dispatch('next_task')['status'], 'ready')
        self.assertEqual(agent.dispatch('next_task')['status'], 'waiting')
        self.assertEqual(len(self.sent), 1)

    def test_same_paper_disjoint_across_accounts_and_short_goal(self):
        self.seed(1, size=55)
        # 去掉 seed 中仅用来测本人回避的那篇，保证两人可接的队列相同。
        s = ld.state()
        s['forms']['A101']['review_first'] = False
        ld.save_state(s)
        self.refresh()
        self.start(count=1)
        first = self.results[1001]['assignments']
        self.assertEqual(len({a['claim'] for a in first}), 50)
        self.assertEqual(self.index['leases'], {})
        # 第二个账号不能重复领已经派出的 50 条，只能拿剩余 5 条和 1 篇新论文。
        req = dict(slots=list(range(1, 51)), papers=['2501.00001', '2501.00002'], limit=1)
        second = self.batch(1002, req, user='carol')['assignments']
        self.assertEqual([a['kind'] for a in second], ['review'] * 5 + ['claim'])
        self.assertEqual(len({a['claim'] for a in first + second[:-1]}), 55)
        self.assertEqual(self.batch(1002, req, user='carol')['assignments'], second)
        self.assertEqual(list(self.index['leases']), ['2501.00001'])

    def test_versions_in_one_request(self):
        with mock.patch.dict(os.environ, DESK_NO_ARXIV=''), mock.patch.object(ci, '_get', return_value=(200,
                '<id>https://arxiv.org/abs/math/0101234v3</id><id>http://arxiv.org/abs/2501.00012v2</id>')) as fetch:
            lookup = claim_batch.versions(['math/0101234', '2501.00012', 'doi:10.1000/one'])
            self.assertEqual(lookup, {'math/0101234': 'v3', '2501.00012': 'v2', 'doi:10.1000/one': 'published'})
            fetch.assert_called_once()
