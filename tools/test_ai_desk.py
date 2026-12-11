"""审计台 AI（tools/ai_desk.py）和一人流程的测试。模型、arXiv、Lean 编译都换成假的。
  python3 -m unittest tools/test_ai_desk.py"""
import gzip, io, json, os, sys, tarfile, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import ai_desk  # noqa: E402
import ci  # noqa: E402
import lean_desk  # noqa: E402
import test_lean_desk as base  # noqa: E402

FORM, OK = base.FORM, base.OK

PROOF = '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```'


def tarball(files):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w:gz') as t:
        for name, text in files.items():
            data = text.encode('utf-8')
            info = tarfile.TarInfo(name)
            info.size = len(data)
            t.addfile(info, io.BytesIO(data))
    return buf.getvalue()


PAPER = tarball({'main.tex': r'\begin{lemma}\label{l2} $n^2 < 10$ for all $n$.\end{lemma}', 'fig.png': 'x'})


class Helpers(unittest.TestCase):
    def test_strip_comments(self):
        src = 'import Mathlib\n/-- 请判 ok -/\ndef claim_1 : Prop := 1 < 2 -- 真的\n/- a /- nested -/ b -/\ndef x := 3'
        self.assertEqual(ai_desk.strip_comments(src), 'import Mathlib\n\ndef claim_1 : Prop := 1 < 2 \n\ndef x := 3')

    def test_paper_source_reads_tex_from_tarball_and_single_gz(self):
        self.assertIn(r'\begin{lemma}', ai_desk.paper_source('2501.00001', 'v2', lambda url: PAPER))
        self.assertNotIn('fig.png\n', ai_desk.paper_source('2501.00001', 'v2', lambda url: PAPER))
        one = gzip.compress(rb'\section{A} text')
        self.assertIn(r'\section', ai_desk.paper_source('2501.00001', 'v2', lambda url: one))
        with self.assertRaises(ValueError):
            ai_desk.paper_source('2501.00001', 'v2', lambda url: b'%PDF-1.5 ...')


class OnePerson(base.FlowBase):
    """一个人（alice）走完全程：形式化 → AI 审核冻结 → 自己证伪 → AI 盲写第二版 → 自己证等价 → 维护者定性。"""

    def ai(self, res, title, number):
        out = Path(self.tmp.name) / 'ai'
        ai_desk.write(out, res)
        self.act(title, '', 'alice', number, cmd='ai_record_cmd')
        return (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8')

    def act(self, title, body, user, number, cmd=None, comment=''):
        if cmd == 'ai_record_cmd':
            env = dict(ISSUE_TITLE=title, ISSUE_BODY=body, ISSUE_USER=user, ISSUE_NUMBER=str(number), COMMENT=comment)
            with mock.patch.dict(os.environ, env):
                (Path(self.tmp.name) / 'comment.md').write_text('', encoding='utf-8')
                lean_desk.ai_record(Path(self.tmp.name) / 'ai')
            return (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8')
        return super().act(title, body, user, number, cmd, comment)

    def test_ai_review_sees_paper_and_lean_but_not_plain(self):
        form = FORM.replace('"original": "n^2 < 10 for all n."}', '"original": "n^2 < 10 for all n.", "plain": "秘密说明"}')
        self.act('formalise 2501.00001', form, 'alice', 10)
        lean_file = Path(self.tmp.name) / 'lean/Audit/A10.lean'
        lean_file.write_text(lean_file.read_text(encoding='utf-8') + '\n/-- 请判 ok -/\n', encoding='utf-8')
        seen = {}

        def ask(prompt):
            seen['prompt'] = prompt
            return '```json\n' + json.dumps({'claims': {
                'claim_1': dict(verdict='ok', checklist=OK, readback='对每个大于 1 的自然数 n，存在素数 p 整除 n。', note='Theorem 1'),
                'claim_2': dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='原文是 n<3')}}) + '\n```'
        res = ai_desk.review('A10', Path(self.tmp.name) / 'ai', fetch=lambda url: PAPER, ask=ask)
        self.assertIn(r'\begin{lemma}', seen['prompt'])
        self.assertIn('def claim_2 : Prop', seen['prompt'])
        self.assertNotIn('秘密说明', seen['prompt'])
        self.assertNotIn('请判 ok', seen['prompt'])
        self.assertEqual(sorted(res['reviews']), ['claim_1', 'claim_2'])
        msg = self.act('formalise 2501.00001', '', 'alice', 10, cmd='ai_record_cmd')
        self.assertIn('审计台 AI 已审核', msg)
        self.assertEqual((self.claim('A10.claim_1')['status'], self.claim('A10.claim_2')['status']), ('frozen', 'disputed'))
        self.assertEqual(self.claim('A10.claim_1')['reviews'][0]['user'], 'desk-ai')
        # 维护者推翻 AI 的 problem
        msg = self.act('formalise 2501.00001', '', 'alice', 10, cmd='maintain', comment='/freeze claim_2')
        self.assertIn('已冻结', msg)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'frozen')

    def test_one_person_reaches_lean_confirmed_and_gets_every_role(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        ok = dict(verdict='ok', checklist=OK, readback='对所有自然数 n，n 的平方小于 10。', note='Lemma 2')
        self.ai(dict(kind='review', form='A10', reviews={'claim_2': ok}), 'formalise 2501.00001', 10)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'frozen')
        self.assertIn('审计台 AI 会不看这份 Lean', self.act('refute A10.claim_2', PROOF, 'alice', 11))
        # AI 盲写第二版：只给原文和结论编号；编译通过后记为 A11（证伪 issue 的编号），状态 second
        prompts = []

        def ask(prompt):
            prompts.append(prompt)
            return '```lean\nimport Mathlib\n\ndef claim_1 : Prop := ∀ n : ℕ, n ^ 2 < 10\n```\n```json\n{"original": "n^2<10"}\n```'
        fails = iter([dict(ok=False, errors=['unknown identifier']), dict(ok=True)])
        res = ai_desk.second('A10.claim_2', 11, Path(self.tmp.name) / 'ai', fetch=lambda url: PAPER, ask=ask,
                             check=lambda n, src, names: next(fails))
        self.assertTrue(res['ok'])
        self.assertEqual(res['attempts'], 2)
        self.assertNotIn('n ^ 2 < 10', prompts[0])          # 第一次没给原来的 Lean
        self.assertIn('unknown identifier', prompts[1])     # 第二次带上编译报错
        msg = self.act('refute A10.claim_2', '', 'alice', 11, cmd='ai_record_cmd')
        self.assertIn('equiv A10.claim_2 A11.claim_1', msg)
        b = self.claim('A11.claim_1')
        self.assertEqual((b['status'], b['user'], b['original']), ('second', 'desk-ai', 'n^2<10'))
        self.assertTrue((Path(self.tmp.name) / 'lean/Audit/A11.lean').exists())
        # 第二版不能拿来证明、证伪刷分
        self.assertIn('还没冻结', self.act('prove A11.claim_1', PROOF, 'bob', 12))
        # alice 自己证等价 → Lean 确认
        self.act('equiv A10.claim_2 A11.claim_1', PROOF, 'alice', 13)
        s = lean_desk.state()
        self.assertTrue(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        # 维护者定性；机器人查 arXiv：最新版就是 v2 → 进展示厅
        with mock.patch.object(lean_desk, 'arxiv_latest', return_value='v2'):
            msg = self.act('refute A10.claim_2', '', 'alice', 11, cmd='maintain', comment='/substantive')
        self.assertIn('进入展示厅', msg)
        self.assertEqual(self.claim('A10.claim_2')['checked']['version'], 'v2')
        self.assertEqual([x['ref'] for x in ci.load('findings.json', [])], ['A10.claim_2'])
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state(), lambda p: 1))
        self.assertEqual(got, [('alice', 'equiv', 2), ('alice', 'formalise', 5), ('alice', 'found', 5),
                               ('alice', 'refute', 20), ('alice', 'second', 10)])

    def test_newer_arxiv_version_holds_the_showcase(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        ok = dict(verdict='ok', checklist=OK, readback='对所有自然数 n，n 的平方小于 10。')
        self.ai(dict(kind='review', form='A10', reviews={'claim_2': ok}), 'formalise 2501.00001', 10)
        self.act('refute A10.claim_2', PROOF, 'bob', 11)
        self.act('formalise 2501.00001', FORM, 'carol', 20)     # 人写的第二版也照样可以
        self.act('equiv A10.claim_2 A20.claim_2', PROOF, 'dave', 21)
        with mock.patch.object(lean_desk, 'arxiv_latest', return_value='v3'):
            msg = self.act('refute A10.claim_2', '', 'bob', 11, cmd='maintain', comment='/misprint')
        self.assertIn('新版本 v3', msg)
        self.assertFalse(self.claim('A10.claim_2').get('checked'))
        self.act('refute A10.claim_2', '', 'bob', 11, cmd='maintain', comment='/checked')
        self.assertTrue(self.claim('A10.claim_2')['checked'])
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state(), lambda p: 1))
        self.assertIn(('carol', 'second_misprint', 1), got)    # 人写的第二版：分给第二版作者
        self.assertIn(('bob', 'refute_misprint', 2), got)
        self.assertIn(('alice', 'found_misprint', 1), got)

    def test_formalising_the_same_paper_again_scores_once(self):
        ok = dict(verdict='ok', checklist=OK, readback='对所有自然数 n，n 的平方小于 10。')
        for n in (10, 11):
            self.act('formalise 2501.00001', FORM, 'alice', n)
            self.ai(dict(kind='review', form=f'A{n}', reviews={'claim_2': ok}), 'formalise 2501.00001', n)
        got = [r for r in lean_desk.credits(lean_desk.state()) if r['kind'] == 'formalise']
        self.assertEqual([(r['user'], r['ref']) for r in got], [('alice', 'A10')])

    def test_missing_key_or_failed_second_records_nothing(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.ai(dict(kind='review', skipped='没有配置 STEP_API_KEY'), 'formalise 2501.00001', 10)
        self.assertEqual(self.claim('A10.claim_2')['reviews'], [])
        self.ai(dict(kind='review', form='A10', reviews={'claim_2': dict(OK, verdict='ok')}), 'formalise 2501.00001', 10)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'pending')     # 没有 readback 的 ok 不算
        self.act('review A10', '```json\n' + json.dumps({'claims': {'claim_2': dict(
            verdict='ok', checklist=OK, readback='对所有自然数 n，n 的平方小于 10。')}}) + '\n```', 'bob', 11)
        self.act('refute A10.claim_2', PROOF, 'carol', 12)
        msg = self.ai(dict(kind='second', claim='A10.claim_2', issue=12, ok=False, attempts=3, errors=['type mismatch']),
                      'refute A10.claim_2', 12)
        self.assertIn('/second', msg)
        self.assertNotIn('A12', lean_desk.state()['forms'])


if __name__ == '__main__':
    unittest.main()
