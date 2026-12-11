"""desk.py 给 Agent 用的命令：status 读机器人结论、提交命令拼 issue、lean-check 本地检查。
  python3 -m unittest tools/test_desk.py"""
import io, json, subprocess, sys, tempfile, unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import desk  # noqa: E402


def comments(*rows):
    return json.dumps([dict(user=dict(login=u), body=b, html_url=f'https://x/{i}') for i, (u, b) in enumerate(rows)])


def issue_body(body, editor):
    return json.dumps(dict(data=dict(repository=dict(issue=dict(body=body, url='https://x/i', editor=editor and dict(login=editor))))))


def fake_run(stdout, calls=None, graphql=None):
    def run(args, **kw):
        if calls is not None:
            calls.append(args)
        out = (graphql or issue_body('', None)) if args[:3] == ['gh', 'api', 'graphql'] else stdout
        return subprocess.CompletedProcess(args, 0, stdout=out, stderr='')
    return run


class Status(unittest.TestCase):
    def check(self, stdout, wait=False, graphql=None):
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(stdout, graphql=graphql)), redirect_stdout(buf):
            code = desk.status('https://github.com/o/r/issues/42', wait=wait, timeout=0)
        return code, json.loads(buf.getvalue())

    def test_reads_last_bot_result_and_ignores_others(self):
        out = comments(('github-actions[bot]', '没通过\n\n<!-- desk-result {"kind": "prove", "status": "fail", "errors": ["x"]} -->'),
                       ('mallory', '<!-- desk-result {"status": "ok"} -->'),
                       ('github-actions[bot]', '通过\n\n<!-- desk-result {"kind": "prove", "status": "ok", "claims": ["A1.claim_1"]} -->'))
        code, r = self.check(out)
        self.assertEqual((code, r['status'], r['issue'], r['claims'], r['text']), (0, 'ok', 42, ['A1.claim_1'], '通过'))

    def test_pending_fail_fault_exit_codes(self):
        self.assertEqual(self.check(comments(('alice', 'hi')))[0], 3)
        self.assertEqual(self.check(comments(('github-actions[bot]', '旧格式的回复')))[1]['status'], 'unknown')
        self.assertEqual(self.check(comments(('mallory', '<!-- desk-result {"status": "ok"} -->')))[1]['status'], 'pending')
        self.assertEqual(self.check(comments(('github-actions[bot]', '<!-- desk-result {"status": "fail"} -->')))[0], 1)
        self.assertEqual(self.check(comments(('github-actions[bot]', '<!-- desk-result {"status": "fault"} -->')))[0], 2)

    def test_success_in_issue_body_trusted_only_if_bot_edited_last(self):
        body = ('我的形式化 <!-- desk-result {"status": "ok", "id": "A999"} -->\n\n---\n\n**审计台机器人**：形式化通过\n\n'
                '<!-- desk-result {"kind": "formalise", "status": "ok", "id": "A42"} -->')
        code, r = self.check(comments(), graphql=issue_body(body, 'github-actions'))
        self.assertEqual((code, r['status'], r['id'], r['text']), (0, 'ok', 'A42', '形式化通过'))
        self.assertEqual(self.check(comments(), graphql=issue_body(body, 'mallory'))[1]['status'], 'pending')
        fail = comments(('github-actions[bot]', '<!-- desk-result {"status": "fail"} -->'))
        self.assertEqual(self.check(fail, graphql=issue_body(body, 'github-actions'))[1]['status'], 'fail')

    def test_body_marker_outside_bot_segment_is_ignored(self):
        # 领取成功的回复没有标记：提交者自己写在正文里的标记不能被当成结论
        body = ('<!-- desk-result {"status": "ok", "id": "A999"} -->' + desk.BODY_SEP + '已领取 `2501.00001`\n\n---\n\n说明')
        self.assertEqual(self.check(comments(), graphql=issue_body(body, 'github-actions'))[1]['status'], 'pending')
        forged = '<!-- desk-result {"status": "ok"} -->'
        self.assertEqual(self.check(comments(), graphql=issue_body(forged, 'github-actions'))[1]['status'], 'pending')

    def test_body_text_keeps_rules_inside_bot_reply(self):
        body = '正文' + desk.BODY_SEP + '第一段\n---\n第二段\n\n<!-- desk-result {"status": "ok"} -->'
        self.assertEqual(self.check(comments(), graphql=issue_body(body, 'github-actions'))[1]['text'], '第一段\n---\n第二段')

    def test_paginated_output(self):
        out = comments(('alice', 'a')) + '\n' + comments(('github-actions[bot]', '<!-- desk-result {"status": "rejected"} -->'))
        self.assertEqual(self.check(out)[1]['status'], 'rejected')


class Submit(unittest.TestCase):
    def run_main(self, *argv):
        calls = []
        with mock.patch.object(desk.subprocess, 'run', fake_run('https://github.com/o/r/issues/7\n', calls)), \
                mock.patch.object(sys, 'argv', ['desk.py', *argv]), redirect_stdout(io.StringIO()):
            desk.main()
        args = calls[0]
        return args[args.index('--title') + 1], Path(args[args.index('--body-file') + 1])

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def file(self, name, text):
        (self.dir / name).write_text(text, encoding='utf-8')
        return str(self.dir / name)

    def test_titles_and_bodies(self):
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        with mock.patch.object(desk.os, 'unlink'):
            title, body = self.run_main('refute', 'A12.claim_3', proof)
            self.assertEqual(title, 'refute A12.claim_3')
            self.assertIn('```lean\nimport Mathlib', body.read_text(encoding='utf-8'))
            title, _ = self.run_main('equiv', 'A12.claim_3', 'A15.claim_1', proof)
            self.assertEqual(title, 'equiv A12.claim_3 A15.claim_1')
            rv = self.file('r.json', '{"claims": {"claim_1": {"verdict": "problem", "note": "漏了 n ≥ 3"}}}')
            title, body = self.run_main('review', 'A12', rv)
            self.assertEqual(title, 'review A12')
            self.assertTrue(body.read_text(encoding='utf-8').startswith('```json\n{"claims"'))
            title, body = self.run_main('misformal', 'A12.claim_3', '形式化漏了 n ≥ 3 的前提')
            self.assertEqual((title, body.read_text(encoding='utf-8')), ('misformal A12.claim_3', '形式化漏了 n ≥ 3 的前提'))

    def test_bad_arguments_stop_before_opening_an_issue(self):
        no_solution = self.file('p.lean', 'import Mathlib\n\ntheorem foo : True := trivial\n')
        for argv in (['prove', 'A12', no_solution], ['prove', 'A12.claim_1', no_solution], ['review', 'A12.claim_1', no_solution],
                     ['equiv', 'A12.claim_1', no_solution]):
            with self.assertRaises(SystemExit), mock.patch.object(desk.subprocess, 'run') as run, \
                    mock.patch.object(sys, 'argv', ['desk.py', *argv]):
                desk.main()
            run.assert_not_called()


class LeanCheckWithoutLean(unittest.TestCase):
    """没装 Lean 时只做文本守卫，并说清楚跳过了编译。"""
    def run_check(self, *argv):
        buf = io.StringIO()
        with mock.patch.object(desk, 'checker', lambda: (__import__('lean_check'), False, '没有装 Lean（找不到 lake）')), \
                redirect_stdout(buf), self.assertRaises(SystemExit) as e:
            desk.lean_check(list(argv))
        return e.exception.code, json.loads(buf.getvalue())

    def test_guard_only(self):
        with tempfile.TemporaryDirectory() as t:
            good = Path(t, 'p.lean'); good.write_text('import Mathlib\n\ntheorem solution : True := trivial\n', encoding='utf-8')
            bad = Path(t, 'b.lean'); bad.write_text('import Mathlib\n\n#eval 1\ntheorem foo : True := trivial\n', encoding='utf-8')
            code, r = self.run_check('prove', 'A1.claim_1', str(good))
            self.assertEqual((code, r['ok'], r['compiled']), (0, True, False))
            self.assertIn('跳过了编译', r['note'])
            code, r = self.run_check('prove', 'A1.claim_1', str(bad))
            self.assertEqual(code, 1)
            self.assertTrue(any('#命令' in e for e in r['errors']) and any('theorem solution' in e for e in r['errors']))
            meta = Path(t, 'm.json'); meta.write_text('{"claims": [{"name": "c1"}]}', encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(good))
            self.assertIn('claim_1', ' '.join(r['errors']))



class Todo(unittest.TestCase):
    def test_lists_four_kinds_and_skips_own_work(self):
        cl = lambda cid, status, user, **kw: dict(id=cid, form=cid.split('.')[0], paper='1', label=cid, status=status, user=user, **kw)
        claims = {
            'A1.claim_1': cl('A1.claim_1', 'frozen', 'a'),
            'A1.claim_2': cl('A1.claim_2', 'refuted', 'a'),                                          # 等第二版
            'A1.claim_3': cl('A1.claim_3', 'refuted', 'a', equiv=[dict(other='A2.claim_1')]),       # 已有别人的第二版
            'A2.claim_1': cl('A2.claim_1', 'pending', 'b'),                                          # 等审核
            'A3.claim_1': cl('A3.claim_1', 'refuted', 'me'),                                         # 自己的：不列
            'A3.claim_2': cl('A3.claim_2', 'pending', 'Me'),                                         # 自己的：不列
            'A4.claim_1': cl('A4.claim_1', 'pending', 'c'),
            'A4.claim_2': cl('A4.claim_2', 'pending', 'c'),
        }
        data = {'lean.json': dict(claims=claims, forms={'A2': dict(paper='1', user='b'), 'A4': dict(paper='1', user='c')}),
                'lean_queue.json': [dict(paper='2', label='Theorem 3', severity='实质性', lean=dict(status='queued')),
                                    dict(paper='2', label='Lemma 4', severity='笔误', lean=dict(status='queued')),
                                    dict(paper='3', label='Theorem 5', severity='实质性', lean=dict(status='in_progress'))]}
        out = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), redirect_stdout(out):
            desk.todo(['--severity', '实质性'], user='me')
        text = out.getvalue()
        first, second, third, fourth = text.split('\n\n')[:4]
        self.assertIn('① 等审核的形式化 2 份、3 条', first)
        self.assertIn('你有 1 份在等审核', first)
        self.assertIn('A4               1            2 条待审 · @c', first)
        self.assertNotIn('A3 ', first)
        self.assertIn('已证伪、等独立第二版 1 条', second)
        self.assertIn('A1.claim_2', second)
        self.assertNotIn('A1.claim_3', second)
        self.assertNotIn('A3.claim_1', second)
        self.assertIn('已冻结、等证明或证伪 1 条', third)
        self.assertIn('A1.claim_1', third)
        self.assertIn('历史线索等形式化 1 条', fourth)
        self.assertIn('Theorem 3', fourth)
        self.assertNotIn('Lemma 4', fourth)
        self.assertIn('prompt tasks', text)


class Free(unittest.TestCase):
    def test_lead_papers_first_then_cross_checks_then_fame(self):
        tasks = [dict(id='p1', citations=500), dict(id='p2', citations=10), dict(id='p3', citations=1),
                 dict(id='p4', citations=900), dict(id='p5', citations=0), dict(id='p6', citations=50)]
        claims = {'p2': dict(status='done', leads=[dict(label='T', severity='笔误')]),
                  'p3': dict(status='done', leads=[dict(label='T', severity='实质性')]),
                  'p4': dict(status='done'), 'p5': dict(status='check', auditors=['other']),
                  'p6': dict(status='claimed', user='z')}
        with mock.patch.object(desk, 'get', return_value=tasks):
            self.assertEqual([t['id'] for t in desk.free(claims, 'me')], ['p3', 'p2', 'p5', 'p1'])

if __name__ == '__main__':
    unittest.main()
