"""离线回归测试。所有论文、摘录及初筛答复均为虚构。"""
from copy import deepcopy
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


# desk_screen 及其依赖使用同目录的顶层导入。兼容直接运行及从仓库根目录发现测试。
sys.path.insert(0, str(Path(__file__).parent))
try:
    import desk_screen
    import screen_evidence as evidence
finally:
    sys.path.pop(0)


PAPER = '2501.01234'
VERSION = PAPER + 'v2'
SOURCE = ('虚构讲义：交替数列\r\n'
          ' \t\r\n'
          '定理 3. 若 w_k > 0 且 w_k ↑ 1，\r'
          '则 x_k = (−1)^k 的加权平均\n'
          '\tM_N = (∑ w_k x_k) / (∑ w_k)\r\n'
          '满足\u00a0 M_N → 0。\n'
          '\n'
          '证明从略。')
PREMISE = '若 w_k > 0 且 w_k ↑ 1，'
CONCLUSION = '加权平均 M_N = (∑ w_k x_k) / (∑ w_k) 满足 M_N → 0。'


def screen(issue=1, paper=PAPER, prompt='核对结论'):
    proposal = dict(issue=issue, id=paper, status='pending')
    reply = dict(formalisable=True, why='可用有限和与极限描述', topic='分析',
                 claim='若 w_k > 0 且 w_k ↑ 1，则加权平均 M_N → 0。',
                 mathlib=['Finset.sum'], notes={'复核': [1, True, None]})
    return desk_screen.encode(proposal, prompt, reply)


class EvidenceTests(unittest.TestCase):
    def test_agy_evidence_requires_an_exact_provider_and_model_pair(self):
        p = dict(issue=1, id=PAPER, status='pending')
        row = desk_screen.encode(p, '核对结论', self.row['reply'], provider='agy')
        receipt = evidence.build(row, VERSION, SOURCE, self.quotes)
        self.assertEqual(receipt['screen_sha256'], desk_screen.digest(row))
        for invalid in (dict(row, provider='codebuddy'), dict(row, model=self.row['model']),
                        dict(row, provider=[]), dict(row, provider='other', model=None)):
            with self.assertRaises(ValueError):
                evidence.build(invalid, VERSION, SOURCE, self.quotes)

    def setUp(self):
        self.row = screen()
        self.quotes = [PREMISE, CONCLUSION]
        self.inputs = (self.row, VERSION, SOURCE, self.quotes)

    def test_tex_only_active_text_enters_new_reviews(self):
        text = (r'\begin{document}' '\r\n'
                r'Cost 12\% so good % old claim' '\r\n'
                r'\begin{comment} hidden statement' '\r'
                r'\end{comment} active result' '\n'
                r'\iffalse wrong \iftrue still wrong\fi \else visible result\fi' '\n'
                r'\iftrue correct text\else inactive alternative\fi' '\n'
                r'\end{document} discarded appendix' '\n'
                r'%%%%% file: part.tex' '\n'
                r'current lemma \endinput ignored material')
        for quote in ('old claim', 'hidden statement', 'still wrong', 'inactive alternative',
                      'discarded appendix', 'ignored material', 'good % old claim'):
            with self.subTest(quote=quote):
                # 旧凭据原样复验，新送审才要求位于有效正文。
                receipt = evidence.build(self.row, VERSION, text, [quote])
                evidence.verify(receipt, self.row, VERSION, text, [quote])
                with self.assertRaisesRegex(ValueError, '正文'):
                    evidence.locate(PAPER, VERSION, text, [quote], check_body=True)
        for quote in (r'Cost 12\% so good', 'active result', 'visible result', 'correct text', 'current lemma'):
            with self.subTest(quote=quote):
                self.assertEqual(evidence.locate(PAPER, VERSION, text, [quote], check_body=True),
                                 evidence.locate(PAPER, VERSION, text, [quote]))

    def test_tex_check_preserves_plain_text_and_does_not_hide_duplicates(self):
        source = 'A discount of 20% always applies.'
        evidence.locate(PAPER, VERSION, source, ['always applies'], check_body=True)
        source = '\\begin{document} A \\iff B %\nnext line'
        evidence.locate(PAPER, VERSION, source, ['A \\iff B % next line'], check_body=True)
        source = r'\begin{document} repeated \begin{comment} repeated \end{comment}'
        with self.assertRaisesRegex(ValueError, '多处匹配'):
            evidence.locate(PAPER, VERSION, source, ['repeated'], check_body=True)

    def test_round_trip_no_text_or_vote_and_no_mutation(self):
        original = deepcopy(self.inputs)
        receipt = evidence.build(*self.inputs)
        saved = json.dumps(receipt, ensure_ascii=False)
        loaded = evidence.loads(saved)
        self.assertIsNone(evidence.verify(loaded, *self.inputs))
        self.assertEqual(self.inputs, original)
        self.assertEqual(loaded, receipt)
        self.assertNotEqual(receipt['kind'], 'screen')
        for key in ('reply', 'formalisable', 'ok', 'vote', 'key'):
            self.assertNotIn(key, receipt)
        for text in ('虚构讲义', '证明从略', PREMISE, '加权平均', self.row['reply']['why']):
            self.assertNotIn(text, saved)
        self.assertEqual(receipt['screen_key'], self.row['key'])
        self.assertEqual(receipt['screen_sha256'], desk_screen.digest(self.row))
        self.assertEqual(receipt['source_sha256'], hashlib.sha256(SOURCE.encode()).hexdigest())
        self.assertEqual(receipt['source_id'], VERSION)
        self.assertEqual([(s['start_line'], s['end_line']) for s in receipt['spans']],
                         [(3, 3), (4, 6)])
        self.assertEqual([s['quote_sha256'] for s in receipt['spans']],
                         [hashlib.sha256(q.encode()).hexdigest() for q in self.quotes])

    def test_match_does_not_certify_math(self):
        # 故意漏掉前提，又把加权平均换成原序列。人工应驳回，定位本身仍然成功。
        self.row['reply']['claim'] = '原序列 x_k → 0。'
        receipt = evidence.build(*self.inputs)
        self.assertIsNone(evidence.verify(receipt, *self.inputs))
        self.assertEqual(self.row['reply']['claim'], '原序列 x_k → 0。')

    def test_same_key_different_answer(self):
        receipt = evidence.build(*self.inputs)
        for change in [dict(why='另一个理由'), dict(claim='原序列收敛'), dict(topic='代数'),
                       dict(model='另一模型'), dict(mathlib=['Filter.Tendsto']),
                       dict(notes={'复核': [True, 1, None]}), dict(extra='补充意见')]:
            with self.subTest(change=change):
                row = screen()
                row['reply'].update(change)
                self.assertEqual(row['key'], self.row['key'])
                with self.assertRaisesRegex(ValueError, 'screen_sha256'):
                    evidence.verify(receipt, row, VERSION, SOURCE, self.quotes)

    def test_object_order_irrelevant(self):
        receipt = evidence.build(*self.inputs)
        row = dict(reversed(list(self.row.items())))
        row['reply'] = dict(reversed(list(row['reply'].items())))
        self.assertEqual(receipt, evidence.build(row, VERSION, SOURCE, self.quotes))

    def test_cannot_reuse_receipt_for_other_input(self):
        receipt = evidence.build(*self.inputs)
        for inputs in [(screen(issue=2), VERSION, SOURCE, self.quotes),
                       (screen(prompt='新提示词'), VERSION, SOURCE, self.quotes),
                       (self.row, PAPER + 'v3', SOURCE, self.quotes),
                       (self.row, VERSION, SOURCE + '改动在摘录外', self.quotes),
                       (self.row, VERSION, SOURCE.replace('\r\n', '\n'), self.quotes),
                       (self.row, VERSION, SOURCE, self.quotes[::-1]),
                       (self.row, VERSION, SOURCE, [PREMISE]),
                       (self.row, VERSION, SOURCE, [PREMISE.replace(' ', '\t'), CONCLUSION])]:
            with self.subTest(inputs=inputs):
                self.assertNotEqual(evidence.build(*inputs)['digest'], receipt['digest'])
                with self.assertRaises(ValueError):
                    evidence.verify(receipt, *inputs)

    def test_forged_receipt_fields(self):
        receipt = evidence.build(*self.inputs)
        bad = [None, [], {}, dict(receipt, accepted=True), dict(receipt, issue=True),
               dict(receipt, schema=1.0), dict(receipt, digest='f' * 64)]
        for key in receipt:
            altered = receipt.copy()
            del altered[key]
            bad.append(altered)
            bad.append(dict(receipt, **{key: None}))
        for change in [dict(start_line=3.0), dict(end_line=4), dict(extra='伪造'),
                       dict(quote_sha256='0' * 64)]:
            altered = deepcopy(receipt)
            altered['spans'][0].update(change)
            # 即使重算最外层摘要，也必须重新核对原始输入。
            del altered['digest']
            altered['digest'] = desk_screen.digest(altered)
            bad.append(altered)
        for altered in bad:
            with self.subTest(receipt=altered), self.assertRaises(ValueError):
                evidence.verify(altered, *self.inputs)

    def test_line_boundaries_and_wrapped_quotes(self):
        for newline in ('\n', '\r', '\r\n'):
            text = newline.join(['α', '', '  n\t≥  1 ', '有 A_n ≤ B_n', '', 'ω'])
            quotes = ['α', '  n ≥\n1 有 A_n ≤\tB_n\n', 'ω']
            spans = evidence.build(self.row, VERSION, text, quotes)['spans']
            self.assertEqual([(s['start_line'], s['end_line']) for s in spans],
                             [(1, 1), (3, 4), (6, 6)])

    def test_mixed_newline_boundaries(self):
        for a, b, c, d in product(('\n', '\r', '\r\n'), repeat=4):
            text = f'{a}\t α ≤ 3{b} \t {c} Ω{d} x² = 2'
            with self.subTest(text=text):
                quotes = ['α ≤ 3', 'Ω x²', '2']
                spans = evidence.build(self.row, VERSION, text, quotes)['spans']
                self.assertEqual([(s['start_line'], s['end_line']) for s in spans],
                                 [(2, 2), (4, 5), (5, 5)])
                with self.assertRaisesRegex(ValueError, '找不到'):
                    evidence.build(self.row, VERSION, text, ['3 Ω'])

    def test_no_rewriting_or_stitching(self):
        for text, quote in [('M_N → 0', 'm_N → 0'), ('x−y', 'x-y'), ('x ≤ y', 'x < y'),
                            ('x² = 1', 'x2 = 1'), ('x ≤ y', 'x y'), ('a\nb', 'ab'),
                            ('ab', 'a b'), ('a-\nb', 'ab'), ('a\n  \nb', 'a b'),
                            ('a b', 'a\n\nb'), ('a\n中间有条件\nb', 'a b'),
                            ('a\fb', 'a b'), ('a\u2029b', 'a b')]:
            with self.subTest(text=text, quote=quote), self.assertRaises(ValueError):
                evidence.build(self.row, VERSION, text, [quote])

    def test_no_partial_words_numbers_or_decimals(self):
        for text, quote in [('x ≤ 100 with equality', 'x ≤ 10'),
                            ('The unweighted mean is bounded', 'weighted mean is bounded'),
                            ('n ≥ 10.5', 'n ≥ 10'), ('n ≥ 10.5', 'n ≥ 10.'),
                            ('10.5 is allowed', '5 is allowed'), ('10.5', '.5'),
                            ('10.50', '10.5'), ('110.5', '10.5'), ('100 cases', '00 cases'),
                            ('boundedness', 'bounded'), ('x_1', 'x'), ('aaaa', 'aaa')]:
            with self.subTest(text=text, quote=quote), self.assertRaisesRegex(ValueError, '找不到'):
                evidence.build(self.row, VERSION, text, [quote])

    def test_only_count_complete_matches_and_allow_sentence_periods_and_chinese(self):
        source = ('The unweighted mean is bounded. n ≥ 10.5.\r\n'
                  'The weighted\nmean is bounded. n ≥ 10. Thus x ≤ 100.\r'
                  '若加权平均有界则取n为10即可。')
        quotes = ['weighted mean is bounded', 'n ≥ 10', 'x ≤ 100.', '10.5',
                  '加权平均有界', 'n为10']
        spans = evidence.build(self.row, VERSION, source, quotes)['spans']
        self.assertEqual([(s['start_line'], s['end_line']) for s in spans],
                         [(2, 3), (3, 3), (3, 3), (1, 1), (4, 4), (4, 4)])
        with self.assertRaisesRegex(ValueError, '多处'):
            evidence.build(self.row, VERSION, source + ' weighted mean is bounded.', [quotes[0]])

    def test_page_break_is_a_barrier_not_a_new_line(self):
        source = 'Preface\n\fThe weighted\nmean is bounded.\n'
        receipt = evidence.build(self.row, VERSION, source, ['The weighted mean is bounded'])
        span, = receipt['spans']
        self.assertEqual((span['start_line'], span['end_line']), (2, 3))
        self.assertEqual(receipt['source_sha256'], hashlib.sha256(source.encode()).hexdigest())
        for newline in ('\r\n', '\r', '\n'):
            source = f'标题{newline}甲\f乙\f\f丙{newline}结尾'
            spans = evidence.build(self.row, VERSION, source, ['甲', '乙', '丙 结尾'])['spans']
            self.assertEqual([(s['start_line'], s['end_line']) for s in spans],
                             [(2, 2), (2, 2), (2, 3)])
            for quote in ['甲乙', '甲 乙', '甲\f乙', '乙 丙']:
                with self.subTest(quote=quote), self.assertRaises(ValueError):
                    evidence.build(self.row, VERSION, source, [quote])

    def test_missing_multiple_overlapping_and_duplicate_quotes(self):
        for text, quotes, reason in [('p q', ['p', 'r'], '片段 2.*找不到'),
                                     ('p q p\nq', ['p q'], '多处'),
                                     ('甲甲甲甲', ['甲甲甲'], '多处'),
                                     ('x ≥ 0', ['x ≥ 0', ' x\t≥\n0'], '重复')]:
            with self.subTest(quotes=quotes), self.assertRaisesRegex(ValueError, reason):
                evidence.build(self.row, VERSION, text, quotes)

    def test_version_required_and_must_agree(self):
        for paper, source_id in [(PAPER, VERSION), (VERSION, VERSION),
                                 ('1201.1234', '1201.1234v12')]:
            evidence.build(screen(paper=paper), source_id, SOURCE, self.quotes)
        for source_id in [None, 2, True, PAPER, 'v2', '2500.12345v1', '2513.12345v1',
                          '2501.01235v2', VERSION + '\n', ' ' + VERSION, VERSION + '.pdf',
                          PAPER + 'V2', PAPER + 'v02', PAPER + 'v0', PAPER + 'v+1',
                          PAPER + 'v２', PAPER + 'v1v2']:
            with self.subTest(source_id=source_id), self.assertRaises(ValueError):
                evidence.build(self.row, source_id, SOURCE, self.quotes)
        for paper in [None, True, '', PAPER + 'v0', PAPER + 'v1', '2501.01235']:
            with self.subTest(paper=paper), self.assertRaises(ValueError):
                evidence.build(dict(self.row, paper=paper), VERSION, SOURCE, self.quotes)

    def test_legacy_arxiv_ids_and_versions(self):
        for paper in ('math/0605740', 'math.GT/0605740', 'quant-ph/0508042'):
            version = paper + 'v12'
            for original in (paper, version):
                inputs = screen(paper=original), version, SOURCE, self.quotes
                receipt = evidence.build(*inputs)
                self.assertEqual(receipt['source_id'], version)
                evidence.verify(receipt, *inputs)
            for suffix in ('', 'v0', 'v01', 'v+1', 'V2', 'v２', 'v1v2', 'v1\n'):
                with self.subTest(suffix=suffix), self.assertRaises(ValueError):
                    evidence.build(screen(paper=paper), paper + suffix, SOURCE, self.quotes)
            with self.assertRaisesRegex(ValueError, '冲突'):
                evidence.build(screen(paper=version), paper + 'v1', SOURCE, self.quotes)
        for wrong in ('math.GT/0605740v1', 'math/0605741v1', VERSION):
            with self.assertRaisesRegex(ValueError, '冲突'):
                evidence.build(screen(paper='math/0605740'), wrong, SOURCE, self.quotes)

    def test_malformed_legacy_ids(self):
        for paper in ('Math/0605740', '-math/0605740', 'math2/0605740', 'math.gt/0605740',
                      'math.G/0605740', 'math.GTX/0605740', 'quant_ph/0508042',
                      'math//0605740', 'math/060574', 'math/06057400', 'math/060574０'):
            with self.subTest(paper=paper), self.assertRaises(ValueError):
                evidence.build(screen(paper=paper), paper + 'v1', SOURCE, self.quotes)

    def test_malformed_screen(self):
        bad = [None, [], {}, dict(self.row, kind='judge'), dict(self.row, extra=1),
               dict(self.row, provider='别处'), dict(self.row, model='错误模型')]
        for key, values in [('issue', [True, 0, -1, 1.0, '1']),
                            ('key', ['', None, 'x' * 64, 'f' * 63, 'f' * 64 + '\n']),
                            ('reply', [None, [], {}])]:
            bad.extend(dict(self.row, **{key: value}) for value in values)
        for change in [dict(formalisable=False), dict(formalisable=1), dict(why=' \n'),
                       dict(claim=''), dict(topic=False), dict(model=None),
                       dict(mathlib=[]), dict(mathlib=[' ']), dict(mathlib=[1]),
                       dict(mathlib='Finset.sum'), dict(mathlib=['n'] * 21)]:
            bad.append(dict(self.row, reply=dict(self.row['reply'], **change)))
        for row in bad:
            with self.subTest(row=row), self.assertRaises(ValueError):
                evidence.build(row, VERSION, SOURCE, self.quotes)

    def test_cannot_certify_text_that_would_be_truncated(self):
        p = dict(issue=1, id=PAPER, status='pending')
        for field in ('claim', 'why', 'model'):
            reply = dict(self.row['reply'], **{field: '字' * 300})
            valid = desk_screen.encode(p, '核对结论', reply)
            evidence.build(valid, VERSION, SOURCE, self.quotes)
            too_long = dict(reply, **{field: reply[field] + '。'})
            with self.assertRaisesRegex(ValueError, field):
                desk_screen.encode(p, '核对结论', too_long)
            with self.assertRaisesRegex(ValueError, field):
                evidence.build(dict(valid, reply=too_long), VERSION, SOURCE, self.quotes)

    def test_reject_controls_in_reply_text(self):
        for key in ('claim', 'why', 'topic', 'model', 'mathlib'):
            row = screen()
            row['reply'][key] = ['\x00'] if key == 'mathlib' else 'x\x00y'
            with self.subTest(key=key), self.assertRaises(ValueError):
                evidence.build(row, VERSION, SOURCE, self.quotes)

    def test_malformed_source_and_quotes(self):
        for value in [None, True, 1, [], {}, b'abc', '  ', '\x00', '\ud800']:
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    evidence.build(self.row, VERSION, value, self.quotes)
                with self.assertRaises(ValueError):
                    evidence.build(self.row, VERSION, SOURCE, [value])
        for quotes in [None, [], PREMISE, {PREMISE: 1}]:
            with self.assertRaises(ValueError):
                evidence.build(self.row, VERSION, SOURCE, quotes)

    def test_strict_json(self):
        for text in ['{"issue":1,"issue":2}', '{"reply":{"x":1,"x":1}}',
                     '{"a":1,"\\u0061":2}', '[NaN]', '[1e999]', '[]{}', None]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                evidence.loads(text)
        cycle = []
        cycle.append(cycle)
        for extra in [float('nan'), float('inf'), {1: 2}, (1, 2), object(), cycle, '\ud800']:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                self.row['reply']['notes'] = extra
                evidence.build(*self.inputs)

    def test_batch_rejects_repeated_issues_or_keys_and_invalid_entries(self):
        def item(row):
            inputs = (row, VERSION, SOURCE, self.quotes)
            return (evidence.build(*inputs), *inputs)

        first, second = item(self.row), item(screen(issue=2))
        self.assertIsNone(evidence.verify_batch(iter([first, second])))
        for duplicate in [first, item(screen(prompt='重试')), item(dict(self.row, issue=3))]:
            with self.assertRaisesRegex(ValueError, '第 2 条.*重复'):
                evidence.verify_batch([first, duplicate])
        for batch in [None, [], [first, None], [first, second[:-1]], [first, ({}, *second[1:])]]:
            with self.assertRaises(ValueError):
                evidence.verify_batch(batch)


class CommandTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.answer = self.root / 'screen.json'
        self.source = self.root / 'source.txt'
        self.quotes = self.root / 'quotes.json'
        self.receipt = self.root / 'receipt.json'
        self.row = screen(issue=125, paper='math.GT/0605740')
        self.raw = b'PrivatePreface\r\n\fThe weighted\nmean is bounded.\r'
        self.answer.write_bytes(json.dumps(self.row, ensure_ascii=False).encode())
        self.source.write_bytes(self.raw)
        self.quotes.write_bytes(b'["The weighted mean is bounded"]')

    def command(self, action, status, *, receipt=None, extra=()):
        args = [sys.executable, '-I', '-B', '-S', evidence.__file__, action,
                '--screen', self.answer, '--source-id', 'math.GT/0605740v2',
                '--source', self.source, '--quotes', self.quotes,
                '--receipt', receipt or self.receipt, *extra]
        proc = subprocess.run(args, capture_output=True, encoding='utf-8', env={}, timeout=10)
        self.assertEqual(proc.stderr, '')
        self.assertEqual(len(proc.stdout.splitlines()), 1)
        for private in (self.root.name, self.row['key'], self.row['reply']['why'],
                        'PrivatePreface', 'weighted', 'PrivateArgument'):
            self.assertNotIn(private, proc.stdout)
        result = json.loads(proc.stdout)
        self.assertEqual(result['status'], status)
        self.assertEqual(proc.returncode, 2 if status == 'error' else 0)
        if status == 'error':
            self.assertTrue(result['reason'])
        else:
            self.assertIs(result['manual_review_required'], True)
            self.assertIn('人工', result['next'])
            self.assertEqual(result['spans'], [dict(start_line=2, end_line=3)])
        return result

    def test_exclusive_create_and_read_only_check(self):
        original = self.answer.read_bytes()
        self.command('check', 'error')
        self.assertFalse(self.receipt.exists())
        self.command('build', 'built')
        saved = self.receipt.read_bytes()
        self.assertEqual(json.loads(saved)['source_sha256'], hashlib.sha256(self.raw).hexdigest())
        self.command('check', 'matched')
        self.assertIn('拒绝覆盖', self.command('build', 'error')['reason'])
        self.command('build', 'error', receipt=self.answer)
        self.assertEqual(self.answer.read_bytes(), original)
        self.assertEqual(self.source.read_bytes(), self.raw)
        self.assertEqual(self.receipt.read_bytes(), saved)

    def test_changed_source_or_newlines_and_forged_receipt(self):
        self.command('build', 'built')
        saved = self.receipt.read_bytes()
        for raw in (self.raw + b'Addendum', self.raw.replace(b'\r\n', b'\n')):
            self.source.write_bytes(raw)
            self.assertIn('source_sha256', self.command('check', 'error')['reason'])
            self.assertEqual(self.receipt.read_bytes(), saved)
        self.source.write_bytes(self.raw)
        forged = json.loads(saved)
        forged['spans'][0]['start_line'] = 1
        self.receipt.write_bytes(json.dumps(forged).encode())
        self.assertIn('spans', self.command('check', 'error')['reason'])

    def test_invalid_inputs_are_private_and_create_nothing(self):
        self.command('build', 'error', extra=['--PrivateArgument', str(self.source)])
        self.quotes.write_bytes(b'["PrivateArgument"]')
        self.command('build', 'error')
        self.quotes.write_bytes(b'{"PrivateArgument":')
        self.command('build', 'error')
        self.source.write_bytes(b'PrivatePreface\xff')
        self.assertIn('UTF-8', self.command('build', 'error')['reason'])
        self.source.unlink()
        self.command('build', 'error')
        self.assertFalse(self.receipt.exists())


if __name__ == '__main__':
    unittest.main()
