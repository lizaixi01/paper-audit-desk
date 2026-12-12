"""模型榜：自报的模型 / Harness / 推理强度怎么读、怎么统一写法、怎么汇总。"""
import json, os, sys, tempfile, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import agents  # noqa: E402
import ci  # noqa: E402
import desk  # noqa: E402
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
from test_lean_desk import FORM, OK_REVIEW, review_body  # noqa: E402

U = agents.UNKNOWN


class NormalizeTests(unittest.TestCase):
    def test_model_names_merge_across_spellings(self):
        for raw, want in {
            'openrouter/anthropic/claude-opus-5.5:free': ('claude-opus-5-5', U),
            'Claude-Opus-5.5': ('claude-opus-5-5', U),
            'GPT-6.2-sol xhigh': ('gpt-6.2-sol', 'xhigh'),
            'gpt-6.1-sol (high)': ('gpt-6.1-sol', 'high'),
            'o4-mini-high': ('o4-mini', 'high'),
            'qwen3.7-plus': ('qwen3.7-plus', U),          # max 是模型名的一部分，不当推理强度剥掉
            'step5-thesis/step-5': ('step-5', U),
            'bedrock/deepseek-v4.1-flash': ('deepseek-v4.1-flash', U),
            '': (U, U), None: (U, U), 'n/a': (U, U),
            '<script>': (U, U),
        }.items():
            with self.subTest(raw=raw):
                self.assertEqual(agents.model(raw), want)

    def test_harness_known_alias_or_other(self):
        self.assertEqual(agents.harness('Claude Code'), 'claude-code')
        self.assertEqual(agents.harness('codex-cli'), 'codex')
        self.assertEqual(agents.harness('my-own-loop'), 'other')
        self.assertEqual(agents.harness(''), U)

    def test_effort_from_field_or_from_model_suffix(self):
        self.assertEqual(agents.normalize(dict(model='gpt-6.2-sol-xhigh'))['effort'], 'xhigh')
        self.assertEqual(agents.normalize(dict(model='gpt-6.2-sol-xhigh', effort='medium'))['effort'], 'medium')
        self.assertEqual(agents.normalize(dict(model='x', effort='turbo'))['effort'], U)

    def test_agent_of_reads_last_tag_and_survives_garbage(self):
        body = 'x\n<!-- desk-agent {"model": "a"} -->\n<!-- desk-agent {"model": "gpt-6.2-sol", "harness": "codex"} -->'
        self.assertEqual(agents.agent_of(body)['model'], 'gpt-6.2-sol')
        self.assertEqual(agents.agent_of('<!-- desk-agent {broken} -->'), agents.normalize({}))
        self.assertEqual(agents.agent_of('no tag'), dict(model=U, harness=U, harness_version=U, effort=U))


class CatalogTests(unittest.TestCase):
    def test_only_catalogued_models_count(self):
        n = lambda m: agents.normalize(dict(model=m))
        self.assertEqual(n('claude-opus-6')['model'], agents.UNKNOWN)          # 编的：记为未报，原文留着
        self.assertEqual(n('claude-opus-6')['model_claimed'], 'claude-opus-6')
        self.assertEqual(n('Gemini 4')['model'], agents.UNKNOWN)               # Gemini 4 有好几个型号：只写系列名不算
        self.assertEqual(n('gemini 4 carbon high')['model'], 'gemini-4-carbon')  # 各型号分开记
        self.assertEqual(n('gemini-neon')['model'], 'gemini-4-neon')
        self.assertEqual(n('gpt-6.3-astra:batch')['model'], 'gpt-6.3-astra')
        self.assertEqual(n('GPT-6.2 Sol xhigh')['model'], 'gpt-6.2-sol')
        self.assertEqual(n('openrouter/deepseek/deepseek-v4.1-flash')['model'], 'deepseek-v4.1-flash')
        self.assertEqual(n('step5-thesis/step-5')['model'], 'step-5')
        self.assertEqual(agents.provider('gemini-4-neon'), 'Google')
        self.assertTrue(desk.check_model('claude-opus-5.5', json.loads(agents.Path(agents.__file__).with_name('models.json').read_text())))
        self.assertIsNone(desk.check_model('claude-opus-6', {'models': agents.CATALOG, 'aliases': {}}))


class BoardTests(unittest.TestCase):
    def test_rows_columns_matrix_and_unreported(self):
        a = lambda m, h, e=U: dict(model=m, harness=h, harness_version=U, effort=e)
        credits = [
            dict(user='alice', kind='audit', points=5, agent=a('gpt-6.2-sol', 'codex', 'xhigh')),
            dict(user='alice', kind='problem', points=25, agent=a('gpt-6.2-sol', 'codex', 'xhigh')),
            dict(user='bob', kind='main', points=3, agent=a('gpt-6.2-sol', 'cursor', 'medium')),
            dict(user='carol', kind='audit', points=5, agent=a('claude-opus-5-5', 'claude-code')),
            dict(user='dave', kind='audit', points=5),                         # 旧记录：未报
            dict(user='erin', kind='audit', points=0, agent=a('x', 'codex')),     # 没分的不进榜
            dict(user='erin', kind='prove', points=99, source='AI4math'),      # 早期内部流水线：不进榜
            dict(user='fred', kind='audit', points=7, agent=a('claude-opus-6', U)),   # 编的模型名：未报
        ]
        b = agents.board(credits)
        top = b['models'][0]
        self.assertEqual((top['name'], top['provider'], top['points'], top['audit'], top['problem'], top['main'], top['users']),
                         ('gpt-6.2-sol', 'OpenAI', 33, 1, 1, 1, 2))
        self.assertEqual(top['efforts'], {'xhigh': 30, 'medium': 3})
        self.assertEqual(b['models'][1]['provider'], 'Anthropic')
        self.assertNotIn('efforts', b['models'][1])     # 全是 unknown 就不列
        self.assertEqual([h['name'] for h in b['harnesses']], ['codex', 'claude-code', 'cursor'])
        self.assertEqual([(c['model'], c['harness'], c['points']) for c in b['matrix']],
                         [('gpt-6.2-sol', 'codex', 30), ('claude-opus-5-5', 'claude-code', 5), ('gpt-6.2-sol', 'cursor', 3)])
        self.assertEqual(b['unreported'], dict(points=12, users=2))
        self.assertEqual(sum(m['points'] for m in b['models']) + b['unreported']['points'], 50)   # 与贡献榜同一份明细
        json.dumps(b)   # 能写成 JSON（没有 set 漏出来）


class RecordTests(unittest.TestCase):
    """端到端：issue 正文带 desk-agent 标记 → 记录 → lean_credits.json 每行带 agent → data/agents.json。"""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        (root / 'data').mkdir()
        (root / 'lean').mkdir()
        self.patches = [mock.patch.object(ci, 'DATA', root / 'data'), mock.patch.object(ci, 'ROOT', root),
                        mock.patch.object(lean_check, 'LEAN', root / 'lean'),
                        mock.patch.object(lean_check, 'check_formalisation', lambda n, src, claims: dict(ok=True, fault=False, errors=[])),
                        mock.patch.object(lean_check, 'check_solution', lambda n, goal, src, mods: dict(ok=True, fault=False, errors=[])),
                        mock.patch.object(ci, 'paper_version', lambda pid, user, given=None: 'v2'),
                        mock.patch.object(ci, 'say', lambda text, quiet=False: None),
                        mock.patch.object(lean_desk, 'PACKAGE', False)]   # 测模型榜，不测审计包
        for p in self.patches:
            p.start()
        self.out = root / 'out'

    def tearDown(self):
        for p in self.patches:
            p.stop()
        self.tmp.cleanup()

    def act(self, title, body, user, number):
        env = dict(ISSUE_TITLE=title, ISSUE_BODY=body, ISSUE_USER=user, ISSUE_NUMBER=str(number), COMMENT='')
        with mock.patch.dict(os.environ, env):
            lean_desk.check(self.out)
            lean_desk.record(self.out)

    def test_agent_flows_into_credits_and_board(self):
        tag = desk.agent_tag(dict(model='GPT-6.2-sol', harness='codex', effort='xhigh'))
        self.act('formalise 2501.00001', FORM + tag, 'alice', 10)
        s = lean_desk.state()
        self.assertEqual(s['forms']['A10']['agent']['model'], 'gpt-6.2-sol')
        lines, _, _ = lean_desk.review_claims(s, 'A10', json.loads(review_body(claim_1=dict(OK_REVIEW))[8:-4])['claims'],
                                              lean_desk.AI_USER, 11)
        s['forms']['A10']['coverage'] = dict(results=['Theorem 1'], missing=[], main='Theorem 1', at=ci.now())
        s['claims']['A10.claim_2'].update(status='refuted', result=dict(kind='refute', user='alice', issue=10))   # 另一条已证伪
        ci.save(lean_desk.STATE, s)
        # 证明是另一次提交，用的是另一个模型：分记在那次提交的模型上
        self.act('prove A10.claim_1', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```'
                 + desk.agent_tag(dict(model='claude-opus-5-5', harness='claude-code')), 'alice', 12)
        rows = {r['kind']: r for r in ci.load('lean_credits.json', [])}
        self.assertEqual(rows['audit']['agent']['model'], 'gpt-6.2-sol')     # 审完一篇：记在形式化那次提交上
        self.assertEqual(rows['main']['agent']['model'], 'claude-opus-5-5')   # 主定理：记在证明那次提交上
        b = ci.load('agents.json', {})
        self.assertEqual(sorted(m['name'] for m in b['models']), ['claude-opus-5-5', 'gpt-6.2-sol'])

    def test_submission_without_tag_is_unreported(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.assertEqual(lean_desk.state()['forms']['A10']['agent']['model'], U)


class DeskClientTests(unittest.TestCase):
    def test_detect_agent_prefers_flags_then_env(self):
        env = {'AI_AGENT': 'claude-code_2-1-337_agent', 'CLAUDE_EFFORT': 'medium', 'DESK_MODEL': 'claude-opus-5-5'}
        self.assertEqual(desk.detect_agent(env), dict(model='claude-opus-5-5', harness='claude-code', harness_version='2.1.337',
                                                      effort='medium'))
        self.assertEqual(desk.detect_agent(env, dict(model='x', effort='high'))['effort'], 'high')
        self.assertEqual(desk.detect_agent({'CODEX_SANDBOX': 'seatbelt'})['harness'], 'codex')
        self.assertEqual(desk.detect_agent({}), {})

    def test_agent_tag_round_trips(self):
        a = dict(model='gpt-6.2-sol', harness='codex', effort='xhigh')
        self.assertEqual(agents.agent_of('body' + desk.agent_tag(a))['model'], 'gpt-6.2-sol')
        self.assertEqual(desk.agent_tag({}), '')


if __name__ == '__main__':
    unittest.main()
