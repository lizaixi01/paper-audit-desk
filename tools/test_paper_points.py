"""历史重算与逐条计分使用同一批独立、已验收的论文结论。"""
import csv
from pathlib import Path
import tempfile
import unittest
from unittest import mock

import ci
import lean_desk as ld
import recompute_scores as scores


def paper(n, reviewers=1):
    labels = [f'Theorem {i}' for i in range(1, n+1)]
    f = dict(id='A1', paper='p', user='author', issue=1, package=True, review_first=True,
             coverage=dict(results=labels, missing=[]))
    state = dict(forms={'A1': f}, claims={})
    for i, label in enumerate(labels, 1):
        cid, sid = f'A1.claim_{i}', f'A1s{i}'
        bid, user = sid + '.claim_1', f'peer{i % reviewers}'
        state['forms'][sid] = dict(id=sid, paper='p', user=user, second_of=cid, issue=i+1)
        state['claims'][cid] = dict(id=cid, form='A1', paper='p', user='author', label=label,
                                    status='proved', reviews=[], reports=[], frozen_at='2026-12-15',
                                    result=dict(user='author', kind='prove', at='2026-12-16', issue=1),
                                    equiv=[dict(other=bid, user=user, at='2026-12-14')])
        state['claims'][bid] = dict(id=bid, form=sid, paper='p', user=user, label=label, status='second',
                                    equiv=[dict(other=cid, user=user, at='2026-12-14')])
    return state


def totals(state, mult=1):
    rows = ld.credits(state, lambda _: mult)
    return [sum(round(r['points'] * 100) for r in rows if r['kind'] == k) / 100 for k in ('audit', 'peer')]


class Contributions(unittest.TestCase):
    def test_square_root_and_same_total_regardless_of_workers(self):
        for n, amount in [(10, [20, 10]), (40, [40, 20]), (90, [60, 30]), (117, [68.41, 34.21])]:
            with self.subTest(n=n):
                self.assertEqual(totals(paper(n)), amount)
                self.assertEqual(totals(paper(n, 50)), amount)
        self.assertEqual(totals(paper(40, 3), 3.3), [132, 66])

    def test_partial_no_skip_and_no_pay_for_unconfirmed_counterexample(self):
        s = paper(10)
        for i in range(4, 11):
            s['claims'][f'A1.claim_{i}'].update(status='refuted', equiv=[])
        self.assertEqual(totals(s), [6, 3])
        self.assertFalse(ld.audited_papers(s))
        self.assertFalse(any(r['complete'] for r in ld.credits(s) if r['kind'] == 'audit'))
        s['forms']['A1'].pop('coverage')
        self.assertEqual(totals(s), [0, 0])

    def test_numbered_french_results_use_the_same_paper_budget(self):
        # 历史论文 math/0008051 的清点保留了法文原编号。
        s = paper(1)
        s['forms']['A1']['coverage']['results'] = ['Théorème 1', 'Theorem 1', 'Lemme 1', 'Corollaire 2']
        self.assertEqual(len(ld.original_results(s['forms']['A1'])), 3)
        self.assertEqual(totals(s), [3.65, 1.83])
        self.assertFalse(ci.states_result('Lemme 1', 'Lemme 1 proof, step 1'))

    def test_split_duplicate_and_proof_step_do_not_multiply_rewards(self):
        s = paper(3, 3)
        s['forms']['A1']['coverage']['results'] = ['Theorem 1', 'theorem 1', 'Remark 2']
        s['claims']['A1.claim_2']['label'] = 'Theorem 1'
        s['claims']['A1.claim_3']['label'] = 'Theorem 1 proof, step 3'
        self.assertEqual(totals(s), [6.32, 3.16])
        rows = [r for r in ld.credits(s) if r['kind'] == 'peer']
        self.assertEqual([(r['points'], r['parts']) for r in rows], [(1.58, 2), (1.58, 2)])
        s['claims']['A1.claim_2'].update(status='pending', equiv=[])
        self.assertEqual(totals(s), [0, 1.58])

    def test_original_wrong_waits_for_decision_and_excludes_self_and_desk(self):
        s = paper(1)
        c = s['claims']['A1.claim_1']
        c.update(status='pending')
        self.assertEqual(totals(s), [0, 0])
        c.update(status='disputed', equiv=[], differ=dict(outcome='unclear'))
        self.assertEqual(totals(s), [0, 0])
        c['differ'].update(outcome='original', at='2026-12-17')
        self.assertEqual(totals(s), [0, 3.16])
        self.assertEqual(ld.credits(s)[0]['at'], '2026-12-17')
        for user in ('Author', ld.AI_USER):
            s['forms']['A1s1']['user'] = s['claims']['A1s1.claim_1']['user'] = user
            self.assertEqual(totals(s), [0, 0])

    def test_preview_read_only_and_repeatable_write(self):
        s = paper(10, 2)
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(ci, 'DATA', Path(tmp)), mock.patch.object(ld, 'state', return_value=s):
            ci.save('lean_credits.json', [dict(user='prior', kind='peer', points=10, source='desk'),
                                          dict(user='first', kind='prove', points=25, source='AI4math')])
            def files():
                return {f.name: f.read_bytes() for f in Path(tmp).glob('*.json')}
            before = files()
            result = scores.recompute()
            self.assertEqual(files(), before)
            self.assertEqual((result['before']['total'], result['after']['total']), (10, 30))
            self.assertEqual((result['complete'], result['partial']), (1, 0))
            self.assertIsNone(result['changes'][-1]['new_rank'])
            path = Path(tmp) / 'board.csv'
            scores.export(path, result)
            with path.open(encoding='utf-8-sig') as f:
                self.assertEqual(len(list(csv.reader(f))), 5)
            scores.recompute(write=True)
            written = files()
            self.assertEqual(ci.load('activity.json', {})['users']['peer0'], {'2026-12-15': 5})
            self.assertEqual(ci.load('leaderboard.json', [])[-1]['early_points'], 25)
            again = scores.recompute(write=True)
            self.assertEqual(again['before'], again['after'])
            self.assertEqual(files(), written)
