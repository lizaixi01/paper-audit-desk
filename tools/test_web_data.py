import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

import web_data


CLAIM = {
    'id': 'A1.claim_1', 'form': 'A1', 'paper': '2501.00001', 'user': 'u', 'label': 'Thm 1',
    'original': '论文原文很长', 'plain': '白话说明', 'status': 'proved',
    'reviews': [{'user': 'desk-ai', 'verdict': 'ok', 'issue': 3, 'at': 't', 'note': '长意见', 'readback': '复述'}],
    'judge': {'passed': True, 'version': {'corrected_in': 'v2'}, 'recompute': 'print(1)', 'reasons': ['r']},
    'result': {'kind': 'prove', 'user': 'u', 'issue': 4, 'at': 't', 'module': 'Sub.S4', 'agent': {'model': 'x'}},
    'differ': {'at': 't', 'verdicts': ['长']},
    'ai_equiv': [{'at': 't', 'errors': ['e']}],
    'attached': [{'name': 'a.lean.txt', 'agent': {}}],
    'reports': [{'status': 'open', 'issue': 9, 'auto': True}],
}


class SlimTest(unittest.TestCase):
    def test_drops_only_unused_text(self):
        out = web_data.slim_claim(CLAIM)
        self.assertNotIn('original', out)
        self.assertEqual(out['reviews'], [{'user': 'desk-ai', 'verdict': 'ok', 'issue': 3, 'at': 't'}])
        self.assertEqual(out['judge'], {'passed': True, 'version': {'corrected_in': 'v2'}})
        self.assertEqual(out['result'], {'kind': 'prove', 'user': 'u', 'issue': 4, 'at': 't', 'module': 'Sub.S4'})
        self.assertEqual(out['differ'], {'at': 't'})
        self.assertEqual(out['ai_equiv'], [{'at': 't'}])
        self.assertIs(out['attached'], True)
        self.assertEqual(out['reports'], CLAIM['reports'])
        self.assertNotIn('plain', out)   # 拆到 lean_detail.json
        for key in ('id', 'form', 'paper', 'user', 'label', 'status'):
            self.assertEqual(out[key], CLAIM[key])

    def test_keeps_backend_view(self):
        """lean_desk.save_state 算好的 view（有没有独立等价、是否确认、是否公示、走到哪一步）原样带给看板，网页只读它。"""
        view = {'equiv': True, 'confirmed': True, 'public': False, 'step': 'gate_wait'}
        self.assertEqual(web_data.slim_claim(dict(CLAIM, view=view))['view'], view)

    def test_does_not_touch_source(self):
        before = json.dumps(CLAIM, sort_keys=True)
        web_data.slim_claim(CLAIM)
        self.assertEqual(json.dumps(CLAIM, sort_keys=True), before)

    def test_null_values_stay(self):
        out = web_data.slim_claim({'id': 'x', 'result': None, 'judge': None, 'attached': None})
        self.assertEqual(out, {'id': 'x', 'result': None, 'judge': None})

    def test_three_files(self):
        form = {'id': 'A1', 'paper': 'p', 'user': 'u', 'version': 'v1', 'issue': 7, 'at': 't',
                'coverage': {'main': 'Thm 1'}, 'skipped': [{'label': 'L', 'why': 'w'}]}
        lean = {'forms': {'A1': form, 'A2': {'id': 'A2', 'paper': 'p', 'user': 'v', 'all_skipped': True, 'skipped': []}},
                'claims': {'A1.claim_1': CLAIM, 'A1.claim_2': {'id': 'A1.claim_2', 'form': 'A1', 'status': 'frozen', 'plain': ''}}}
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'lean.json'
            src.write_text(json.dumps(lean), encoding='utf-8')
            out = {k: json.loads(v) for k, v in web_data.render(src).items()}
            with mock.patch.object(web_data, 'SOURCE', src), redirect_stdout(io.StringIO()):
                self.assertEqual(web_data.main([d]), 0)
            self.assertEqual(sorted(p.name for p in Path(d).iterdir()),
                             ['lean.json', 'lean_detail.json', 'lean_index.json', 'lean_list.json'])
        self.assertEqual(out['index'], {'forms': {
            'A1': {'paper': 'p', 'user': 'u', 'version': 'v1', 'issue': 7, 'claims': [['claim_1', 'proved'], ['claim_2', 'frozen']]},
            'A2': {'paper': 'p', 'user': 'v', 'all_skipped': True, 'claims': []},
        }})
        self.assertEqual(out['list']['forms']['A1'], {k: v for k, v in form.items() if k != 'skipped'})
        self.assertNotIn('plain', out['list']['claims']['A1.claim_1'])
        # 文字只收有内容的；合回去就是 lean.json 里的原样。
        self.assertEqual(out['detail'], {'forms': {'A1': form['skipped']},
                                         'claims': {'A1.claim_1': {'label': 'Thm 1', 'plain': '白话说明'}}})


def _claim(cid, user, status='refuted', **kw):
    return {'id': cid, 'form': cid.split('.')[0], 'user': user, 'status': status, **kw}


class ViewTest(unittest.TestCase):
    """claim_view 的每一档：用 ci.published / ci.lean_confirmed 判定，和问题页同一口径。"""

    def view(self, **kw):
        partner = _claim('B1.claim_1', 'other', status='second')
        c = _claim('A1.claim_1', 'me', equiv=[{'other': 'B1.claim_1'}], **kw)
        return web_data.claim_view(c, {c['id']: c, partner['id']: partner})

    def test_not_confirmed(self):
        c = _claim('A1.claim_1', 'me', status='frozen')
        self.assertIsNone(web_data.claim_view(c, {c['id']: c}))
        # 搭档是自己写的不算
        mine = _claim('B1.claim_1', 'ME', status='second')
        c = _claim('A1.claim_1', 'me', equiv=[{'other': 'B1.claim_1'}])
        self.assertIsNone(web_data.claim_view(c, {c['id']: c, mine['id']: mine}))

    def test_stages(self):
        self.assertEqual(self.view(judge={'passed': True}), 'done')
        self.assertEqual(self.view(checked={'at': 't'}), 'done')
        self.assertEqual(self.view(), 'gate_wait')
        self.assertEqual(self.view(judge={'passed': False}), 'gate_failed')
        self.assertEqual(self.view(judge={'passed': False, 'version': {'corrected_in': 'v3'}}), 'corrected')
        self.assertEqual(self.view(judge={'passed': True}, reports=[{'status': 'open', 'auto': True}]), 'gate_review')
        self.assertEqual(self.view(judge={'passed': True}, reports=[{'status': 'open'}, {'status': 'open', 'auto': True}]), 'reported')
        self.assertEqual(self.view(judge={'passed': True}, reports=[{'status': 'closed'}]), 'done')

    def test_corrected_version_in_index(self):
        partner = _claim('B1.claim_1', 'other', status='second')
        c = _claim('A1.claim_1', 'me', equiv=[{'other': 'B1.claim_1'}], judge={'version': {'corrected_in': 'v3'}})
        idx = web_data.lean_index({'forms': {'A1': {'id': 'A1'}}, 'claims': {c['id']: c, partner['id']: partner}})
        self.assertEqual(idx['forms']['A1']['claims'], [['claim_1', 'refuted', 'corrected', 'v3']])


if __name__ == '__main__':
    unittest.main()


class Models(unittest.TestCase):
    def test_list_keeps_physics_model_notes(self):
        lean = dict(forms={}, claims={}, models={'doi:10.5277/oa160312': '几何光学近似'})
        self.assertEqual(web_data.slim_lean(lean)['models'], {'doi:10.5277/oa160312': '几何光学近似'})
        self.assertNotIn('models', web_data.slim_lean(dict(forms={}, claims={})))
