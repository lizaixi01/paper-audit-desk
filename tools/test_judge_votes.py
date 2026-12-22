"""定性票的跨渠道去重、缓存和重新公示。"""
import unittest
from unittest.mock import patch

import ai_desk
import judge_votes
import lean_desk


def vote(provider, model, level='实质性'):
    return dict(provider=provider, model=model, severity=level, reason='test')


class IndependentVotes(unittest.TestCase):
    def setUp(self):
        self.first = vote('route1', 'Google/Gemini-Pro:free')
        self.duplicate = vote('route2', 'gemini-flash')
        self.other = vote('route3', 'gpt-6')
        self.c = dict(id='c', status='refuted', result=dict(issue=1), severity='实质性')
        self.s = dict(claims={'c': self.c})

    def test_sources(self):
        for other in (self.duplicate, vote('ROUTE1', 'gpt'), vote('new', 'flash_lite'),
                      vote('', 'gpt'), vote('new', ''), vote('new', 'Gemma-4')):
            self.assertEqual(judge_votes.prefix([self.first, other, self.other]), [self.first])
        self.assertEqual(len(judge_votes.prefix([vote('a', 'foo/bar'), vote('b', 'bar:free')])), 1)
        with self.assertRaises(ValueError):
            judge_votes.validate(dict(severity='实质性', reasons=[self.first]))

    def test_invalid_tiebreak_and_resume(self):
        held = [self.first, dict(self.other, severity='轻微'), self.duplicate]
        self.c['judge_held'] = dict(key=ai_desk._held_key(self.c), votes=held)
        with self.assertRaisesRegex(ValueError, '缺少第二家'):
            judge_votes.check_state(self.s)
        with patch.object(ai_desk, '_judge', side_effect=RuntimeError('timeout')):
            result = ai_desk.judge(self.s, 'c')
        self.assertEqual(result['held']['votes'], held[:2])
        lean_desk.apply_ai(self.s, result)
        judge_votes.check_state(self.s)

    @patch.object(lean_desk, 'confirmed', return_value=True)
    def test_record_and_rejudge(self, _):
        v = dict(kind='judge', claim='c', severity='实质性', reasons=[self.first, self.duplicate], agree=True)
        lean_desk.apply_ai(self.s, v)
        self.assertNotIn('judge', self.c)
        self.assertTrue(lean_desk.transient(self.c['judge_error']))
        j = self.c['judge'] = dict(independence_pending=True, passed=False, version=dict(ok=True),
                                   recompute=dict(ok=True), scale=3)
        self.assertEqual(lean_desk.rejudge_todo(self.s), [self.c])
        lean_desk.apply_ai(self.s, dict(v, rejudge=True))
        self.assertFalse(j['passed'])
        lean_desk.apply_ai(self.s, dict(v, rejudge=True, reasons=[self.first, self.other]))
        self.assertTrue(j['passed'])
        self.assertEqual(lean_desk.rejudge_todo(self.s), [])
        judge_votes.check_state(self.s)
