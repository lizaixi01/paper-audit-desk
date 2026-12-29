"""仓库规矩：原来写在 AGENTS.md / CLAUDE.md / reviewer.md 里、能机器检查的，都在这里查。报错信息就是规则说明。"""
import ast, io, json, re, subprocess, sys, tempfile, unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import ci  # noqa: E402
import desk  # noqa: E402
import guard_pr  # noqa: E402
import issue_notes  # noqa: E402
import lean_desk  # noqa: E402

DESK = ast.parse((ROOT / 'tools/desk.py').read_text(encoding='utf-8'))
TOOLS = [p for p in sorted((ROOT / 'tools').glob('*.py')) if not p.name.startswith('test_')]
WEB = sorted([*(ROOT / 'web/src').rglob('*.ts'), *(ROOT / 'web/src').rglob('*.tsx')])
PROMPTS = [*sorted((ROOT / 'prompt').glob('*.md')), ROOT / 'join-zh.txt']
DOCS = [ROOT / 'README.md', ROOT / 'HANDOFF.md',
        *(p for p in (ROOT / 'AGENTS.md', ROOT / 'CLAUDE.md', ROOT / 'AUDIT_STANDARD.md') if p.is_file()),
        *sorted((ROOT / 'docs').glob('*.md'))]


def read(p):
    return p.read_text(encoding='utf-8')


def rel(p):
    return str(p.relative_to(ROOT))


def py_strings(path):
    """Python 里会发出去的字符串（不含 docstring、注释），带行号。"""
    tree = ast.parse(read(path))
    docs = {id(n.body[0].value) for n in ast.walk(tree)
            if isinstance(n, (ast.Module, ast.FunctionDef, ast.ClassDef)) and n.body and isinstance(n.body[0], ast.Expr)}
    return [(n.lineno, n.value) for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and id(n) not in docs]


def run_desk(*argv):
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.object(sys, 'argv', ['desk.py', *argv]), redirect_stdout(out), redirect_stderr(err):
        old = desk.JSON
        try:
            code = desk.cli()
        finally:
            desk.JSON = old
    return code, out.getvalue()


class DeskCli(unittest.TestCase):
    def setUp(self):
        for name, value in (('self_update', None), ('me', 'alice')):
            p = mock.patch.object(desk, name, return_value=value)
            p.start(); self.addCleanup(p.stop)
        for name in ('gh', 'get', 'fetch', 'login'):   # 用法错要在联网、开 issue 之前就拦下
            p = mock.patch.object(desk, name, side_effect=AssertionError(f'用法错时不该调用 {name}'))
            p.start(); self.addCleanup(p.stop)

    def test_stdlib_only(self):
        mods = {a.name.split('.')[0] for n in ast.walk(DESK) if isinstance(n, ast.Import) for a in n.names}
        mods |= {n.module.split('.')[0] for n in ast.walk(DESK) if isinstance(n, ast.ImportFrom)}
        self.assertEqual(mods - set(sys.stdlib_module_names), set(), 'desk.py 单文件下载运行，只能用标准库')

    def test_dispatch_matches_command_table_and_help(self):
        main = next(n for n in DESK.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
        used = set()
        for n in ast.walk(main):
            if isinstance(n, ast.Compare) and ast.unparse(n.left) == 'a[0]' and isinstance(n.ops[0], (ast.Eq, ast.In)):
                c = n.comparators[0]
                used |= {x.value for x in ast.walk(c) if isinstance(x, ast.Constant)}
        self.assertEqual(used - {'help', *desk.RETIRED}, set(desk.COMMANDS), '新命令要加进 desk.COMMANDS')
        for c in desk.COMMANDS:
            self.assertRegex(desk.__doc__, rf'desk\.py (?:\S+\|)*{c}\b', f'--help 里没有 {c}')

    def test_exit_codes_come_from_the_table(self):
        for n in ast.walk(DESK):
            if isinstance(n, ast.Call) and ast.unparse(n.func) == 'sys.exit' and n.args and isinstance(n.args[0], ast.Constant):
                v = n.args[0].value
                self.assertTrue(isinstance(v, str) or v in set(desk.EXIT.values()), f'desk.py:{n.lineno} 退出码 {v} 不在 EXIT 表里')

    def test_bad_usage_prints_one_json_error_and_no_traceback(self):
        """任何命令给错参数、给错文件，--json 时都只打印一个 JSON（status=error、errors 说怎么改），退出码 1。"""
        cases = [(c, 'x', 'y', '/没有/这个文件', 'z') for c in desk.COMMANDS if c not in ('login', 'mine', 'tasks', 'todo', 'add')]
        cases += [('nosuch',), ('claim',), ('add',), ('formalise', '2501.00001', '/没有.json', '/没有.lean'),
                  ('lean-check', 'formalise', '/没有.json', '/没有.lean'), ('lean-check',), ('mine', '--user'),
                  ('tasks', '--limit', 'x'), ('todo', '--limit'), ('tasks', '--topic'), ('status', '1', '--timeout', 'x')]
        for argv in cases:
            with self.subTest(argv=argv):
                code, out = run_desk(*argv, '--json')
                r = json.loads(out)
                self.assertEqual((code, r['status']), (1, 'error'))
                self.assertTrue(r['errors'][0])

    def test_unreadable_or_misshapen_files_are_usage_errors(self):
        """文件有问题就说文件有问题（退出码 1），不能算成机器问题让 Agent 原样重试。"""
        with tempfile.TemporaryDirectory() as t:
            bad, meta, lean = Path(t, 'bad.lean'), Path(t, 'm.json'), Path(t, 'c.lean')
            bad.write_bytes(b'\xff\xfe\x00'); lean.write_text('import Mathlib\n', encoding='utf-8')
            b = str(bad)
            cases = [('second', 'A1.claim_1', b), ('prove', 'A1.claim_1', b), ('refute', 'A1.claim_1', b), ('solve', 'A1', b),
                     ('equiv', 'A1.claim_1', 'A2.claim_1', b), ('misformal', 'A1.claim_1', b)]
            for argv in cases:
                with self.subTest(argv=argv[0]):
                    code, out = run_desk(*argv, '--json')
                    self.assertEqual((code, json.loads(out)['status']), (1, 'error'))
            for shape in ('["x"]', '5', '{"claims": ["x"]}', '{"claims": 5}', '不是 JSON'):
                meta.write_text(shape, encoding='utf-8')
                with self.subTest(meta=shape):
                    code, out = run_desk('lean-check', 'formalise', str(meta), str(lean), '--json')
                    self.assertEqual((code, json.loads(out)['status']), (1, 'error'))

    def test_missing_gh_says_install_it(self):
        with mock.patch.object(desk, 'mine', side_effect=FileNotFoundError(2, 'No such file or directory', 'gh')):
            code, out = run_desk('mine', '--json')
        self.assertEqual(code, 1)
        self.assertIn('没有找到 gh', json.loads(out)['errors'][0])

    def test_unexpected_crash_is_a_fault_json(self):
        with mock.patch.object(desk, 'mine', side_effect=RuntimeError('boom')):
            code, out = run_desk('mine', '--json')
        self.assertEqual((code, json.loads(out)['status']), (desk.EXIT['fault'], 'fault'))

    def test_constants_copied_into_desk_match_the_backend(self):
        self.assertEqual((desk.PEER_CUTOFF, desk.SECOND_REDOS), (lean_desk.PEER_CUTOFF, lean_desk.SECOND_REDOS))
        hours = re.search(r'PEER_GRACE_HOURS = (\d+)', read(ROOT / 'web/src/lib/aiTodo.ts'))
        self.assertEqual(int(hours.group(1)), lean_desk.PEER_GRACE_HOURS)


class Replies(unittest.TestCase):
    def test_mentions_are_neutralised_outside_code(self):
        self.assertEqual(ci.no_mentions('由 @alice 领取，见 a@b.com'), '由 `alice` 领取，见 a@b.com')
        self.assertEqual(ci.no_mentions('由@alice领取了'), '由`alice`领取了')
        keep = '`@alice` ```lean\n@Nat.add x\n``` <!-- desk-result {"u": "@bob"} --> @[simp]'
        self.assertEqual(ci.no_mentions(keep), keep)

    def test_every_outbound_path_uses_it(self):
        sent = []
        def run(*a, **kw):
            sent.append(a)
            return mock.Mock(returncode=0, stdout='')
        issue_notes.send([dict(issue=1, text='请 @alice 看')], run=run)
        self.assertNotIn('@alice', ' '.join(sent[0]))

    def test_only_the_reply_action_touches_issues(self):
        """关 issue 会发邮件：成功的只打 done、不关，这套判断只在 commit-and-reply 里。"""
        for p in [*(ROOT / '.github/workflows').glob('*.yml'), *TOOLS]:
            self.assertNotRegex(read(p), r'gh issue close', f'{rel(p)}：关 issue 只能走 .github/actions/commit-and-reply')


# 说论文 / 作者「错了」的话：只许出现在「不代表…」「不说…」这样的否定里（AUDIT_STANDARD 第 6 节）
VERDICT = re.compile(r'(?:论文|作者)[^，。；、\n]{0,4}(?:错了|有错|搞错|出错|不可信)')
NEGATED = re.compile(r'(?:不代表|不说|不写|不等于|不能说|别说|也不说)[^。；\n]{0,12}$')
STALE = {   # 已取消的规则：文案里不能再当成现行规则写
    r'^(?!.*(?:没有|不再有|取消|不设)[^。\n]{0,12}公示期)(?!.*公示期[^。\n]{0,6}取消).*公示期': '公示期 2026-12-12 已取消：过了自动关卡当场公示',
    r'(?<!不做)(?<!没有)(?<!取消)人工审核(?!已?取消)': '审核由审计台 AI 做；真人看过的叫「人工核实」（L3）',
    r'(?:提交|submit)[^。\n]{0,6}Python (?:脚本|审计结果)': 'Python 提交 2026-12-10 已停收',
}


def shown_text():
    """给人或参与者的 Agent 看的文字：网页、SEO、提示词、参与说明、机器人回复。"""
    for p in [*WEB, ROOT / 'web/seo-routes.json', ROOT / 'web/index.html', *(p for p in PROMPTS if p.name != 'audit-zh.md')]:
        for i, line in enumerate(read(p).splitlines(), 1):
            if not re.match(r'\s*(//|/?\*)', line):
                yield rel(p), i, line
    for p in TOOLS:
        for i, s in py_strings(p):
            yield rel(p), i, s


class Wording(unittest.TestCase):
    def test_no_verdict_on_papers_or_authors(self):
        for f, i, s in shown_text():
            for m in VERDICT.finditer(s):
                self.assertRegex(s[:m.start()], NEGATED, f'{f}:{i}「{m.group()}」：只写具体事实，不说论文或作者错了')

    def test_stale_patterns_allow_saying_a_rule_is_gone(self):
        for ok in ('没有公示期', '公示期已取消', '不再有公示期', '取消了 7 天公示期', '不做人工审核'):
            self.assertFalse([p for p in STALE if re.search(p, ok)], ok)
        for bad in ('公示期 7 天', '等 7 天公示期', '由人工审核'):
            self.assertTrue([p for p in STALE if re.search(p, bad)], bad)

    def test_no_stale_rules(self):
        for f, i, s in shown_text():
            for pattern, why in STALE.items():
                self.assertNotRegex(s, pattern, f'{f}:{i}：{why}')


class References(unittest.TestCase):
    def test_desk_commands_named_anywhere_exist(self):
        known = {'help', *desk.COMMANDS, *desk.RETIRED}
        for p in [*WEB, *PROMPTS, *DOCS, *TOOLS]:
            for m in re.finditer(r'python3 (?:tools/)?desk\.py ([a-z][a-z-]*)', read(p)):
                self.assertIn(m.group(1), known, f'{rel(p)} 写了不存在的命令 desk.py {m.group(1)}')

    def test_doc_links_and_code_references_resolve(self):
        for p in DOCS:
            for target in re.findall(r'\]\((?!https?:|#|mailto:)([^)#\s]+)', read(p)):
                self.assertTrue((p.parent / target).exists(), f'{rel(p)} 链到不存在的 {target}')
        sources = [*TOOLS, *WEB, *(ROOT / '.github').rglob('*.yml'), *PROMPTS, *(ROOT / 'tools').glob('test_*.py')]
        for p in sources:
            for doc in re.findall(r'(?<![\w-])(?:docs/)?[A-Z][A-Z_]+\.md\b', read(p)):
                self.assertTrue((ROOT / doc).exists(), f'{rel(p)} 提到不存在的 {doc}')

    def test_section_references_exist(self):
        for p in [*TOOLS, *WEB, *DOCS, *(ROOT / '.github').rglob('*.yml')]:
            for doc, sec in re.findall(r'((?:docs/)?[A-Z][A-Z_]+\.md)(?:\]\([^)]*\))?「([^」]+)」', read(p)):
                path = ROOT / doc if (ROOT / doc).exists() else p.parent / doc
                heads = re.findall(r'(?m)^#+ (.+)$', read(path))
                self.assertTrue(any(sec in h for h in heads), f'{rel(p)} 指向 {doc}「{sec}」，没有这一节')

    def test_lean_version_in_join_text_matches_the_toolchain(self):
        tool = read(ROOT / 'lean/lean-toolchain').strip().split(':')[1]
        for p in PROMPTS:
            for v in re.findall(r'Lean (v4\.\d+\.\d+)', read(p)):
                self.assertEqual(v, tool, f'{rel(p)} 写的 Lean 版本和 lean/lean-toolchain 不一致')


class Workflows(unittest.TestCase):
    def test_python_sandbox_does_not_need_writable_lean_files(self):
        """快车道保留断网、自检和输出目录。只有编译 Lean 才开放 Lean 目录的写权限。"""
        action = read(ROOT / '.github/actions/lean-sandbox/action.yml')
        setup = action.split('    - name: sandbox user, no network\n', 1)[1].split('    - name: ', 1)[0]
        check, writable, probe = action.split('    - name: check sandbox before granting access\n', 1)[1].split('    - name: ', 2)
        for step in (setup, check, probe):
            self.assertIn("if: ${{ inputs.cache-only != 'true' }}", step)
            self.assertNotIn('chmod -R', step)
        for tool in ('iptables', 'ip6tables'):
            self.assertIn(f'sudo {tool} -A OUTPUT -m owner --uid-owner outsider -j REJECT', setup)
            self.assertIn(f'sudo {tool} -C OUTPUT -m owner --uid-owner outsider -j REJECT', check)
        self.assertIn('mkdir -p out', check)
        self.assertIn("if: ${{ inputs.lean == 'true' && inputs.cache-only != 'true' }}", writable)
        self.assertIn('chmod -R a+rwX lean/.check lean/Audit lean/Sub lean/.lake/build', writable)
        self.assertIn('sandbox python ok', probe)
        self.assertIn('if sudo -u outsider curl', probe)

    def test_sandbox_setup_overlaps_only_the_cache_and_fails_closed(self):
        action = read(ROOT / '.github/actions/lean-sandbox/action.yml')
        self.assertLess(action.index('id: sandbox_user'), action.index('id: elan'))
        self.assertLess(action.index('id: packages'), action.index('check sandbox before granting access'))
        self.assertLess(action.index('check sandbox before granting access'), action.index('sudo -u outsider'))
        self.assertIn("USER_STATE: '${{ steps.sandbox_user.outputs.state }}'", action)

        def script(name):
            block = action.split(f'    - name: {name}\n', 1)[1].split('\n    - ', 1)[0]
            return block.split('      run: |\n', 1)[1]

        start = script('sandbox user, no network')
        check = script('check sandbox before granting access')
        # 使用假命令，包含空格的目录。测试不调用真实 sudo，也不改动系统用户或防火墙。
        stub = """
sleep() { command sleep 0.05; }
sudo() {
  echo "$*" >> calls
  [ "$1 $2" != "$FAIL" ]
}
"""
        for failure in ('', 'useradd --system', 'iptables -A', 'ip6tables -A',
                        'iptables -C', 'ip6tables -C', 'timeout'):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory(prefix='lean user ') as d:
                work = Path(d)
                env = dict(PATH='/usr/bin:/bin', GITHUB_WORKSPACE=d, GITHUB_OUTPUT=str(work / 'output'),
                           RUNNER_TEMP=d, WITH_LEAN='true', FAIL=failure)
                if failure == 'timeout':
                    env['USER_STATE'] = d
                    (work / 'log').touch()
                    # 只模拟计时，缺少结果文件时必须阻止访问。
                    run = 'sleep() { :; }\n' + check
                else:
                    subprocess.run(['bash', '-ec', stub + start], env=env, cwd=d, check=True, timeout=5)
                    env['USER_STATE'] = (work / 'output').read_text().strip().split('=', 1)[1]
                    run = check
                result = subprocess.run(['bash', '-ec', stub + run], env=env, cwd=d,
                                        capture_output=True, timeout=6)
                self.assertEqual(result.returncode == 0, not failure, result.stderr)
                self.assertEqual((work / 'out').is_dir(), not failure)
                calls = (work / 'calls').read_text() if (work / 'calls').exists() else ''
                self.assertEqual('chmod o+x' in calls, not failure)
                if not failure:
                    self.assertEqual([r.split()[0] for r in calls.splitlines()],
                                     ['useradd', 'iptables', 'ip6tables', 'iptables', 'ip6tables', 'chmod'])

    def test_sandbox_probes_lean_in_the_toolchain_directory(self):
        """elan 没有默认版本。从仓库根探测，会把找不到版本误判成工具链不可读。"""
        action = read(ROOT / '.github/actions/lean-sandbox/action.yml')
        self.assertTrue((ROOT / 'lean/lean-toolchain').is_file())
        self.assertRegex(action, r'if ! \(cd lean && sudo -u outsider [^\n]* lean --version[^\n]*\); then')
        self.assertIn('sudo chmod -R a+rX /opt/elan', action)

    def test_data_sync_is_not_triggered_by_push(self):
        """GITHUB_TOKEN 推的提交不触发 push，写了也等不到：数据同步只能用 workflow_run + schedule。"""
        for name in ('sync-pages', 'cn-mirror'):
            on = re.search(r'(?ms)^on:\n(.*?)^\S', read(ROOT / f'.github/workflows/{name}.yml')).group(1)
            self.assertNotRegex(on, r'(?m)^  push:', f'{name}.yml 不要加 push 触发')
            self.assertIn('workflow_run:', on)
            self.assertIn('schedule:', on)

    def test_bot_paths_need_a_data_title(self):
        files = ['tools/ci.py', 'data/lean.json', 'lean/Audit/A1.lean', 'lean/lakefile.toml']
        self.assertEqual(guard_pr.problems('fix(x): y', files), ['data/lean.json', 'lean/Audit/A1.lean'])
        self.assertEqual(guard_pr.problems('data: 改引用数', files), [])
        self.assertIn('guard_pr.py', read(ROOT / '.github/workflows/pr.yml'))

    def test_worktree_leaves_bot_paths_alone(self):
        """盲测里 6 次有 5 次，Agent 为了在页面上看到新字段，用 Python 直接重写了 data/。deny 规则只拦 Edit，这里在本地就报。
        只看没暂存的改动：合并 main 时暂存区里本来就有机器人的数据；提交进 PR 的由 guard_pr.py 在 CI 里拦。"""
        out = subprocess.run(['git', 'ls-files', '-m', '-o', '--exclude-standard', '--', *guard_pr.BOT_PATHS], cwd=ROOT, capture_output=True, text=True)
        if out.returncode:
            self.skipTest('不在 git 仓库里')
        self.assertEqual(out.stdout.splitlines()[:10], [],
                         '工作区改了机器人推的文件：用 git checkout -- data lean/Audit lean/Sub 还原；要看新字段的效果，在仓库外的副本里生成')

    def test_root_instructions_stay_small(self):
        """2026-12-16 盲测：12KB 指令没比 0.7KB 好出 2 分，花费约两倍。新规矩先写成测试；真要加字，先删别的。"""
        names = subprocess.run(['git', 'ls-files', '--', 'AGENTS.md', 'CLAUDE.md', '.claude/*.md', '.cursor/*.md*', '.cursorrules'],
                               cwd=ROOT, capture_output=True, text=True).stdout.split()   # 只算进了仓库的，不算 .claude/worktrees
        size = sum(len((ROOT / n).read_bytes()) for n in names if (ROOT / n).is_file())
        self.assertLessEqual(size, 1500, f'给 Agent 的常驻指令共 {size} 字节，超过 1500')


if __name__ == '__main__':
    unittest.main()
