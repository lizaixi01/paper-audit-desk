"""双版本核对（arXiv 最新版 + 期刊正式版与勘误/勘正）与维护者 /corrected 命令的单元测试。"""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import ai_desk  # noqa: E402
import ci  # noqa: E402
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
import venue  # noqa: E402


class VenueErrataDetectionTests(unittest.TestCase):
    def test_match_erratum_catches_1201_5088_and_rejects_false_positives(self):
        # 1. 真实命中：1201.5088（Elsevier 未填 Crossmark update-to，标题 + 期刊 + 作者均一致）
        real_hit = dict(
            source='crossref_title', doi='10.1016/j.jnt.2012.08.002',
            title='Corrigendum to “Identities involving Frobenius–Euler polynomials arising from non-linear differential equations” [J. Number Theory 132 (12) (2012) 2854–2865]',
            venue='Journal of Number Theory', year=2013, authors=['Kim'], update_to_dois=[],
        )
        self.assertTrue(venue._match_erratum(
            'Identities involving Frobenius–Euler polynomials arising from non-linear differential equations',
            '10.1016/j.jnt.2012.05.033', 'Journal of Number Theory', 2012, ['Taekyun Kim'], real_hit,
        ))

        # 2. 拒绝短标题撞词误报（1301.0369 vs Galois hulls）
        fp_short = dict(
            source='crossref_title', doi='10.1007/s12095-022-00602-6',
            title='Correction to: Galois hulls of constacyclic codes over finite fields',
            venue='Cryptography and Communications', year=2022, authors=['Debnath', 'Prakash'], update_to_dois=[],
        )
        self.assertFalse(venue._match_erratum(
            'Constacyclic codes over finite fields', '10.1016/j.ffa.2012.10.001',
            'Finite Fields and Their Applications', 2012, ['Bocong Chen'], fp_short,
        ))

        # 3. 拒绝同作者姐妹篇勘误（2507.06655 奇特征 vs char 2 姐妹篇 update-to 另一 DOI）
        fp_companion = dict(
            source='crossref_title', doi='10.1112/tlm3.70035',
            title='Corrigendum: The 3-sparsity of Xn-1 over finite fields of characteristic 2',
            venue='Transactions of the London Mathematical Society', year=2026, authors=['Cheng'],
            update_to_dois=['10.1112/tlm3.70026'],
        )
        self.assertFalse(venue._match_erratum(
            'The $3$-sparsity of $X^n-1$ over finite fields', None, None, 2025, ['Kaimin Cheng'], fp_companion,
        ))

        # 4. 拒绝勘误年份早于原论文年份的误报
        fp_old = dict(
            source='openalex_erratum', doi='10.1016/j.laa.2015.07.029',
            title='Corrigendum to “On the signless Laplacian spectra of k-trees”',
            venue='Linear Algebra and its Applications', year=2015, authors=['Zhang'], is_erratum_type=True,
        )
        self.assertFalse(venue._match_erratum(
            'On the signless Laplacian spectra of k-trees', '10.1016/j.laa.2017.01.029',
            'Linear Algebra and its Applications', 2017, ['Zhang'], fp_old,
        ))

        # 5. Crossref 结构化 updates:{doi} 直接采信
        structured = dict(
            source='crossref_updates', doi='10.1000/err.1', title='Erratum', venue='J. Math.', year=2025, authors=[],
        )
        self.assertTrue(venue._match_erratum('Any Title', '10.1000/orig.1', 'J. Math.', 2024, ['Alice'], structured))

    def test_find_published_and_errata_combines_crossref_openalex_and_arxiv(self):
        ax_xml = '''<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
  <entry>
    <id>http://arxiv.org/abs/1201.5088v1</id>
    <published>2012-01-24T00:00:00Z</published>
    <title>Identities involving Frobenius-Euler polynomials arising from non-linear differential equations</title>
    <author><name>Taekyun Kim</name></author>
    <arxiv:doi>10.1016/j.jnt.2012.05.033</arxiv:doi>
    <arxiv:journal_ref>Journal of Number Theory 132 (2012) 2854-2865</arxiv:journal_ref>
  </entry>
</feed>'''

        def fake_get(url):
            if 'export.arxiv.org' in url:
                return ax_xml
            if 'api.crossref.org/works/10.1016' in url:
                return json.dumps({'message': {
                    'DOI': '10.1016/j.jnt.2012.05.033',
                    'title': ['Identities involving Frobenius–Euler polynomials arising from non-linear differential equations'],
                    'container-title': ['Journal of Number Theory'],
                    'issued': {'date-parts': [[2012, 12]]},
                    'author': [{'family': 'Kim'}],
                }})
            if 'filter=updates' in url:
                return json.dumps({'message': {'items': []}})
            if 'query.title=' in url:
                return json.dumps({'message': {'items': [{
                    'DOI': '10.1016/j.jnt.2012.08.002',
                    'title': ['Corrigendum to “Identities involving Frobenius–Euler polynomials arising from non-linear differential equations” [J. Number Theory 132 (12) (2012) 2854–2865]'],
                    'container-title': ['Journal of Number Theory'],
                    'issued': {'date-parts': [[2013, 2]]},
                    'author': [{'family': 'Kim'}],
                }]}})
            if 'api.openalex.org/works/https' in url:
                return json.dumps({'title': 'Identities involving Frobenius–Euler polynomials arising from non-linear differential equations',
                                   'primary_location': {}, 'open_access': {}})
            if 'type%3Aerratum' in url or 'type:erratum' in url:
                return json.dumps({'results': [{
                    'doi': 'https://doi.org/10.1016/j.jnt.2012.08.002',
                    'title': 'Corrigendum to “Identities involving Frobenius–Euler polynomials arising from non-linear differential equations”',
                    'publication_year': 2013,
                    'authorships': [{'author': {'display_name': 'Taekyun Kim'}}],
                    'primary_location': {'source': {'display_name': 'Journal of Number Theory'},
                                         'pdf_url': 'https://www.sciencedirect.com/science/article/pii/S0022314X12002338/pdf'},
                    'open_access': {'oa_url': 'https://www.sciencedirect.com/science/article/pii/S0022314X12002338/pdf'},
                }]})
            return None

        with tempfile.TemporaryDirectory() as td, mock.patch.object(venue, 'DATA', Path(td)):
            res = venue.find_published_and_errata('1201.5088', get_fn=fake_get)
        self.assertTrue(res['check_ok'])
        self.assertEqual(res['doi'], '10.1016/j.jnt.2012.05.033')
        self.assertEqual(len(res['errata']), 1)
        self.assertEqual(res['errata'][0]['doi'], '10.1016/j.jnt.2012.08.002')
        self.assertEqual(res['errata'][0]['oa_url'], 'https://www.sciencedirect.com/science/article/pii/S0022314X12002338/pdf')


class DualVersionGateAndCorrectedCommandTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        (self.root / 'data').mkdir()
        (self.root / 'lean' / 'Audit').mkdir(parents=True)
        (self.root / 'lean' / 'Sub').mkdir(parents=True)
        (self.root / 'lean' / 'Audit' / 'A2490.lean').write_text(
            'import Mathlib\nnamespace Audit.A2490\ndef claim_4 : Prop := 1 = 2\nend Audit.A2490\n', encoding='utf-8'
        )
        (self.root / 'lean' / 'Sub' / 'S2491.lean').write_text(
            'import Mathlib\nimport Audit.A2490\nnamespace Sub.S2491\ntheorem solution : ¬ Audit.A2490.claim_4 := by decide\nend Sub.S2491\n',
            encoding='utf-8',
        )
        self.patches = [
            mock.patch.object(ci, 'DATA', self.root / 'data'),
            mock.patch.object(ci, 'ROOT', self.root),
            mock.patch.object(lean_check, 'LEAN', self.root / 'lean'),
            mock.patch.object(venue, 'DATA', self.root / 'data'),
        ]
        for p in self.patches:
            p.start()

    def tearDown(self):
        for p in reversed(self.patches):
            p.stop()
        self.tmp.cleanup()

    def _base_state(self):
        return {
            'forms': {
                'A2490': {'id': 'A2490', 'paper': '1201.5088', 'version': 'v1', 'user': 'alice', 'issue': 2490, 'at': '2026-12-12T00:00:00Z'},
                'A2490s4': {'id': 'A2490s4', 'paper': '1201.5088', 'version': 'v1', 'user': 'desk-ai', 'second_of': 'A2490.claim_4'},
            },
            'claims': {
                'A2490.claim_4': {
                    'id': 'A2490.claim_4', 'form': 'A2490', 'paper': '1201.5088',
                    'label': 'Corollary 2, (53)', 'original': 'F^N(t,x)=...', 'status': 'refuted', 'user': 'alice',
                    'reviews': [], 'reports': [],
                    'result': {'kind': 'refute', 'issue': 2491, 'user': 'alice', 'module': 'Sub.S2491', 'name': 'solution', 'at': '2026-12-12T08:00:00Z'},
                    'equiv': [{'other': 'A2490s4.claim_1', 'module': 'Sub.S2490s4', 'user': 'desk-ai'}],
                },
                'A2490s4.claim_1': {
                    'id': 'A2490s4.claim_1', 'form': 'A2490s4', 'paper': '1201.5088',
                    'label': 'Corollary 2, (53)', 'status': 'second', 'user': 'desk-ai',
                    'reviews': [], 'reports': [], 'equiv': [{'other': 'A2490.claim_4', 'user': 'desk-ai'}],
                },
            },
        }

    def test_paywalled_erratum_blocks_auto_publish_fail_closed(self):
        s = self._base_state()
        pub_stub = lambda pid: {
            'paper': pid, 'doi': '10.1016/j.jnt.2012.05.033', 'venue': 'Journal of Number Theory', 'year': 2012,
            'errata': [{
                'doi': '10.1016/j.jnt.2012.08.002',
                'title': 'Corrigendum to Identities involving Frobenius-Euler polynomials',
                'year': 2013, 'url': 'https://doi.org/10.1016/j.jnt.2012.08.002',
                'oa_url': 'https://paywall.example/erratum.pdf', 'source': 'crossref_title',
            }],
            'check_ok': True,
        }

        def fake_fetch(url):
            if 'paywall.example' in url:
                return b'<html><body>Just a moment...</body></html>'
            return b'\\documentclass{article}\\begin{document}Corollary 2\\end{document}'

        sources = iter(('openai', 'google'))

        def fake_ask(prompt):
            if 'Classify it' in prompt:
                source = next(sources)
                ai_desk._TLS.last_call = dict(provider=source, model=source)
                return '```json\n{"severity": "substantive", "reason": "main result affected"}\n```'
            return '```python\nprint("CONFIRMED")\n```\n```json\n{"fact": "按论文定义反例成立"}\n```'

        res = ai_desk.judge(
            s, 'A2490.claim_4', fetch=fake_fetch, ask=fake_ask,
            run=lambda code: (0, 'CONFIRMED\n'), latest=lambda pid: 'v1', errata_check=pub_stub,
        )
        self.assertFalse(res['version']['ok'])
        self.assertTrue(res['version'].get('erratum_pending'))

        notes = lean_desk.apply_ai(s, res, write=False)
        c = s['claims']['A2490.claim_4']
        self.assertFalse(c['judge']['passed'])
        self.assertFalse(ci.published(c, s['claims']))
        self.assertEqual(lean_desk.recompute_todo(s), [])   # 不会卡在重算重试循环
        self.assertTrue(any('暂不自动公示' in msg and '/corrected A2490.claim_4' in msg for _, msg in notes))

    def test_readable_oa_erratum_marks_corrected_in_and_zeroes_problem_credits(self):
        s = self._base_state()
        pub_stub = lambda pid: {
            'paper': pid, 'doi': '10.1016/j.jnt.2012.05.033', 'venue': 'Journal of Number Theory', 'year': 2012,
            'errata': [{
                'doi': '10.1016/j.jnt.2012.08.002', 'title': 'Corrigendum (2013)', 'year': 2013,
                'url': 'https://doi.org/10.1016/j.jnt.2012.08.002',
                'oa_url': 'https://oa.example/corrigendum.txt', 'source': 'crossref_title',
            }],
            'check_ok': True,
        }

        def fake_fetch(url):
            if 'oa.example' in url:
                return ('In our 2012 paper, Corollary 2 equation (53) had an alternating sign error and is hereby corrected ' * 5).encode()
            return b'\\documentclass{article}\\begin{document}Corollary 2\\end{document}'

        sources = iter(('openai', 'google'))

        def fake_ask(prompt):
            if 'Classify it' in prompt:
                source = next(sources)
                ai_desk._TLS.last_call = dict(provider=source, model=source)
                return '```json\n{"severity": "substantive", "reason": "main"}\n```'
            if 'journal erratum / corrigendum' in prompt:
                return '```json\n{"fixed": true, "quote": "Corollary 2 (53) is hereby corrected"}\n```'
            return '```python\nprint("CONFIRMED")\n```\n```json\n{"fact": "fact"}\n```'

        res = ai_desk.judge(
            s, 'A2490.claim_4', fetch=fake_fetch, ask=fake_ask,
            run=lambda code: (0, 'CONFIRMED\n'), latest=lambda pid: 'v1', errata_check=pub_stub,
        )
        self.assertFalse(res['version']['ok'])
        self.assertIn('2013 期刊勘误', res['version']['corrected_in'])
        notes = lean_desk.apply_ai(s, res, write=False)
        c = s['claims']['A2490.claim_4']
        self.assertFalse(ci.published(c, s['claims']))
        self.assertEqual(ci.claim_view(c, s['claims'])['step'], 'corrected')
        self.assertEqual([r for r in lean_desk.credits(s) if r['kind'].startswith('problem')], [])
        self.assertTrue(any('已在 2013 期刊勘误' in msg for _, msg in notes))

    def test_oa_journal_version_diff_catches_silent_fix_without_erratum(self):
        s = self._base_state()
        pub_stub = lambda pid: {
            'paper': pid, 'doi': '10.1000/j.fixed', 'venue': 'J. Math.', 'year': 2024,
            'oa_pdf': 'https://journal.example/paper.txt', 'errata': [], 'check_ok': True,
        }

        def fake_fetch(url):
            if 'journal.example' in url:
                return ('Published version of the paper with corrected Corollary 2 statement and full proof. ' * 5).encode()
            return b'\\documentclass{article}\\begin{document}Corollary 2\\end{document}'

        sources = iter(('openai', 'google'))

        def fake_ask(prompt):
            if 'Classify it' in prompt:
                source = next(sources)
                ai_desk._TLS.last_call = dict(provider=source, model=source)
                return '```json\n{"severity": "substantive", "reason": "main"}\n```'
            if 'published journal version' in prompt:
                return '```json\n{"unchanged": false, "quote": "Fixed in published journal version"}\n```'
            return '```python\nprint("CONFIRMED")\n```\n```json\n{"fact": "fact"}\n```'

        res = ai_desk.judge(
            s, 'A2490.claim_4', fetch=fake_fetch, ask=fake_ask,
            run=lambda code: (0, 'CONFIRMED\n'), latest=lambda pid: 'v1', errata_check=pub_stub,
        )
        self.assertFalse(res['version']['ok'])
        self.assertIn('期刊发表版', res['version']['corrected_in'])
        self.assertTrue(res['version']['journal']['checked'])

    def test_maintain_corrected_withdraws_published_finding_and_credits(self):
        s = self._base_state()
        s['claims']['A2490.claim_4']['severity'] = '实质性'
        s['claims']['A2490.claim_4']['judge'] = dict(
            severity='实质性', passed=True, scale=3, at='2026-12-12T08:43:54Z',
            version=dict(latest='v1', ok=True), recompute=dict(ok=True),
        )
        lean_desk.save_state(s)
        lean_desk.sync(s)
        # 撤回前：在 findings.json 里且计 30 分
        self.assertEqual([x['ref'] for x in ci.load('findings.json', [])], ['A2490.claim_4'])
        self.assertEqual([(r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state())],
                         [('alice', 'problem', 30)])

        env = dict(
            ISSUE_TITLE='formalise 1201.5088', ISSUE_NUMBER='2490', ISSUE_USER='alice',
            COMMENT='/corrected A2490.claim_4 2013 期刊勘误 (10.1016/j.jnt.2012.08.002)',
            COMMENTER='lizaixi01',
        )
        with mock.patch.dict(os.environ, env), mock.patch.object(ci, 'say') as mock_say:
            lean_desk.maintain()
        msg = mock_say.call_args[0][0]
        self.assertIn('2013 期刊勘误 (10.1016/j.jnt.2012.08.002)', msg)

        s2 = lean_desk.state()
        c = s2['claims']['A2490.claim_4']
        self.assertFalse(ci.published(c, s2['claims']))
        self.assertEqual(c['view']['step'], 'corrected')
        self.assertEqual(c['judge']['version']['corrected_in'], '2013 期刊勘误 (10.1016/j.jnt.2012.08.002)')
        self.assertEqual(ci.load('findings.json', []), [])
        self.assertEqual(lean_desk.credits(s2), [])


if __name__ == '__main__':
    unittest.main()
