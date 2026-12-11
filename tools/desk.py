"""论文审计台命令行（单文件，不用 clone 仓库；需要 python3 和已登录的 gh）。
下载：curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py
  python3 tools/desk.py tasks [--topic 方向] [--limit 20] [--search 关键词] [--all]   列出可领取的论文（等交叉复核的排在前面）
      --all 也列出有人全部跳过、标了“暂时没法形式化”的论文（标「跳过」，排在最后），供第二人独立判断
  python3 tools/desk.py claim <arXiv 编号>                     领取一篇（开一个 issue，机器人自动登记）
  python3 tools/desk.py claim --topic <方向>                   在某个方向里自动领下一篇
  方向：seq 序列与密码函数 · code 编码理论 · graph 图论与组合 · nt 数论与代数 · alg 算法与复杂度 · other 其他数学
  python3 tools/desk.py prompt <arXiv 编号>                    打印 Lean 形式化提示词
  python3 tools/desk.py todo [--severity 实质性] [--limit 20]   现在最缺人的 Lean 任务：等第二版、等证伪、等审核、等形式化的历史线索
  python3 tools/desk.py prompt tasks                          打印处理这些任务的提示词（给 AI 助手）
  python3 tools/desk.py formalise <arXiv 编号> <meta.json> <claims.lean>   交 Lean 形式化（开 formalise issue）
  python3 tools/desk.py formalise <arXiv 编号> <meta.json>                全部写不出时（claims 为空、skipped 写明原因）只交 JSON
  python3 tools/desk.py review A<n> <review.json>               审核别人的形式化（七项清单，见 docs/LEAN_PROCESS.md）
  python3 tools/desk.py prove A<n>.claim_k <proof.lean>          交 Lean 证明（正文要有 theorem solution）
  python3 tools/desk.py refute A<n>.claim_k <proof.lean>         交 Lean 证伪（solution : ¬ 命题）
  python3 tools/desk.py equiv A<n>.claim_k A<m>.claim_j <proof.lean>   证明两份形式化等价
  python3 tools/desk.py misformal A<n>.claim_k <说明.md 或一句话>       报告形式化写错了
  以上提交命令都可以加 --wait：等机器人回复，最后一行打印 JSON 结果。

  python3 tools/desk.py status <issue 号或链接> [--wait] [--timeout 秒]
      读机器人的结论，打印一行 JSON：{"status": "ok|fail|fault|rejected|pending", "id": …, "errors": [...]}
      退出码：0 ok · 1 fail/rejected · 2 fault（机器问题，可重交）· 3 还没回复 · 4 机器人回复了但没有 JSON（旧 issue）
  python3 tools/desk.py lean-check formalise <meta.json> <claims.lean>
  python3 tools/desk.py lean-check prove|refute A<n>.claim_k <proof.lean>
  python3 tools/desk.py lean-check equiv A<n>.claim_k A<m>.claim_j <proof.lean>
      提交前在本地跑和 CI 一样的检查（文本守卫、编译、类型、公理），打印 JSON。
      编译要在本仓库的 clone 里运行（lean/ 下先 lake exe cache get；目标命题要先 git pull 拿到）；
      没有 clone 或没装 Lean 时只做文本守卫，并说明跳过了编译。
  （Python 审计提交 submit/check 已于 2026-12-10 停收）
  python3 tools/desk.py add <arXiv 编号> [为什么值得审]         推荐一篇没人审过的论文进待领池（机器人查重）"""
import importlib.util, json, os, re, subprocess, sys, tempfile, time, urllib.request
from pathlib import Path

REPO = os.environ.get('PAPER_DESK_REPO', 'lizaixi01/paper-audit-desk')
SITE = os.environ.get('PAPER_DESK_SITE', f'https://{REPO.split("/")[0]}.github.io/{REPO.split("/")[1]}')
ROOT = Path(__file__).resolve().parents[1]


def fetch(path):
    with urllib.request.urlopen(f'{SITE}/{path}', timeout=30) as r:
        return r.read().decode()


def get(name):
    try:
        return json.loads(fetch(f'data/{name}'))
    except Exception:  # noqa: BLE001
        local = ROOT / 'data' / name
        if local.exists():
            return json.loads(local.read_text(encoding='utf-8'))
        sys.exit(f'读不到 {SITE}/data/{name}，检查网络')


def gh(*args, body=None):
    with tempfile.NamedTemporaryFile('w', suffix='.md', delete=False, encoding='utf-8') as f:
        f.write(body or '')
    out = subprocess.run(['gh', 'issue', 'create', '-R', REPO, *args, '--body-file', f.name], capture_output=True, text=True)
    os.unlink(f.name)
    if out.returncode:
        sys.exit(out.stderr.strip() or 'gh 失败：先运行 gh auth login')
    url = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else ''
    print(url)
    return url


def me():
    out = subprocess.run(['gh', 'api', 'user', '--jq', '.login'], capture_output=True, text=True)
    return out.stdout.strip()


def lead_rank(c):
    """0 有实质性历史线索 · 1 有其他历史线索 · 2 没有（和 ci.lead_rank 一致）。"""
    leads = (c or {}).get('leads') or []
    return 0 if any(x.get('severity') == '实质性' for x in leads) else 1 if leads else 2


def free(claims, user='', flagged=False):
    """可领取的论文：有历史线索等形式化的最先（实质性优先），然后是等交叉复核的（自己没审过），最后是没人审过的。
    Python 时期审完、但线索还没人形式化的论文（claims 里有 leads）重新开放。
    有人全部跳过、标了“暂时没法形式化”的（skip_reports）默认不列出；flagged=True 时列出并排在最后。"""
    def ok(t):
        c = claims.get(t['id'])
        return (flagged or not t.get('skip_reports')) and (
            not c or (c['status'] == 'check' and user not in c.get('auditors', [])) or (c['status'] == 'done' and c.get('leads')))
    rows = [t for t in get('tasks.json') if ok(t)]
    # 线索优先，再交叉复核，其余按引用数从高到低（知名论文有赏金）
    return sorted(rows, key=lambda t: (bool(t.get('skip_reports')), lead_rank(claims.get(t['id'])),
                                       claims.get(t['id'], {}).get('status') != 'check', -(t.get('citations') or 0)))


def tasks(argv):
    limit = int(argv[argv.index('--limit') + 1]) if '--limit' in argv else 20
    q = argv[argv.index('--search') + 1].lower() if '--search' in argv else ''
    tp = argv[argv.index('--topic') + 1] if '--topic' in argv else ''
    claims = get('claims.json')
    rows = [t for t in free(claims, me(), '--all' in argv) if q in ((t.get('title') or '') + (t.get('field') or '')).lower() and (not tp or t.get('topic') == tp)]
    print(f'可领取 {len(rows)} 篇（标「线索」的有历史线索要覆盖、「复核」的是交叉复核，优先做）：')
    for t in rows[:limit]:
        c = claims.get(t['id'])
        tag = '跳过' if t.get('skip_reports') else '线索' if (c or {}).get('leads') else '复核' if c else '    '
        cites = t.get('citations') or 0
        bounty = '赏金×3' if cites >= 100 else '赏金×2' if cites >= 50 else ''
        print(f"{t['id']:15} {tag} {bounty:6} 引用{cites:<5} {(t.get('field') or '')[:16]:16} {(t.get('title') or '')[:70]}")


def todo(argv, user=None):
    """现在最缺人的 Lean 任务：
    ① 等审核的形式化（最缺人：形式化要冻结了才算分，才能证明或证伪；等审核的太多时自己也交不了新的）；
    ② 已证伪、还缺另一个人独立形式化 + equiv 的命题；③ 已冻结、等证明或证伪的命题；④ 还没人形式化的历史线索。
    自己的形式化不能审核、不能给自己写第二版，这两类里不列出。"""
    limit = int(argv[argv.index('--limit') + 1]) if '--limit' in argv else 20
    sev = argv[argv.index('--severity') + 1] if '--severity' in argv else ''
    user = (me() if user is None else user).lower()
    lean = get('lean.json')
    claims, forms = lean.get('claims', {}), lean.get('forms', {})

    def second_done(c):
        return any((claims.get(e['other']) or {}).get('status') not in (None, 'retired')
                   and claims[e['other']].get('user', '').lower() != c.get('user', '').lower() for e in c.get('equiv', []))

    pending, mine, reviews = {}, set(), set()
    for c in claims.values():
        if c.get('status') == 'pending':
            if c.get('user', '').lower() != user:
                pending.setdefault(c['form'], []).append(c)
            else:
                mine.add(c['form'])
        for r in c.get('reviews') or []:
            if r.get('user', '').lower() == user:
                reviews.add(r.get('issue'))
    rows = sorted(pending.items())
    print(f'① 等审核的形式化 {len(rows)} 份、{sum(len(v) for _, v in rows)} 条（最缺人；python3 desk.py review A<n> review.json，'
          f'七项清单全勾才算 ok；审一份 4 分。你有 {len(mine)} 份在等审核，'
          f'等审核的超过 {3 + len(reviews)} 份就要先审一份别人的才能再交）：')
    for fid, cs in rows[:limit]:
        f = forms.get(fid, {})
        print(f"{fid:16} {f.get('paper', cs[0]['paper']):12} {len(cs)} 条待审 · @{f.get('user', cs[0].get('user', ''))}")
    need = sorted((c for c in claims.values() if c.get('status') == 'refuted' and not second_done(c)
                   and c.get('user', '').lower() != user), key=lambda c: c['id'])
    print(f'\n② 已证伪、等独立第二版 {len(need)} 条（不看原形式化，python3 desk.py formalise <arXiv 编号> 独立写一遍，'
          f'再 python3 desk.py equiv <这条> <你的那条> proof.lean；做完就是 Lean 确认：你拿 10 分 × 赏金，证伪者拿 20 分 × 赏金）：')
    for c in need[:limit]:
        print(f"{c['id']:16} {c['paper']:12} {str(c.get('label') or '')[:70]}")
    frozen = sorted((c for c in claims.values() if c.get('status') == 'frozen'), key=lambda c: c['id'])
    print(f'\n③ 已冻结、等证明或证伪 {len(frozen)} 条（python3 desk.py prove|refute <编号> proof.lean，最先通过的算数；证伪被确认 20 分 × 赏金，证明 3 分）：')
    for c in frozen[:limit]:
        print(f"{c['id']:16} {c['paper']:12} {str(c.get('label') or '')[:70]}")
    leads = [x for x in get('lean_queue.json') if (x.get('lean') or {}).get('status') == 'queued' and (not sev or x.get('severity') == sev)]
    print(f'\n④ 历史线索等形式化 {len(leads)} 条（python3 desk.py claim <arXiv 编号> 领取，照常 formalise，务必覆盖这条结论）：')
    for x in leads[:limit]:
        print(f"{x['paper']:12} {x.get('severity') or '':4} {str(x.get('label') or '')[:70]}")
    print('\n做法：python3 desk.py prompt tasks（给 AI 助手的说明）')


def check(path):
    d = json.loads(Path(path).read_text(encoding='utf-8'))
    ok = True
    for c in d.get('claims', []):
        if c.get('status') not in ('pass', 'fail', 'untestable'):
            print('✗ status 只能是 pass/fail/untestable：', c.get('label')); ok = False; continue
        if not c.get('script'):
            print('·', c.get('label'), c['status'], '（无脚本）'); ok = ok and c['status'] != 'fail'; continue
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, 'c.py').write_text(c['script'], encoding='utf-8')
            try:
                p = subprocess.run([sys.executable, '-I', 'c.py'], cwd=tmp, capture_output=True, text=True, timeout=120)
                line = ([l for l in p.stdout.splitlines() if l.startswith('CHECK ')] or ['没有 CHECK 行'])[-1]
            except subprocess.TimeoutExpired:
                line = '超时'
        agree = line.split()[1:2] == [c['status']]
        ok = ok and agree
        print('✓' if agree else '✗', c.get('label'), c['status'], '|', line[:160])
    print('可以提交' if ok else '有问题，先修好再提交')
    return ok


CLAIM = re.compile(r'^A\d+\.claim_\d+$')
FORM = re.compile(r'^A\d+$')
BOT = 'github-actions[bot]'
RESULT = re.compile(r'<!-- desk-result (\{.*?\}) -->', re.S)
BODY_SEP = '\n\n---\n\n**审计台机器人**：'   # 和 .github/actions/commit-and-reply 追加到正文的分隔一致
EXIT = {'ok': 0, 'fail': 1, 'rejected': 1, 'fault': 2, 'pending': 3, 'unknown': 4}


def need(ok, usage):
    if not ok:
        sys.exit('用法：python3 desk.py ' + usage)


def fit(body, files, title):
    """issue 正文上限 65536 字：太长就把文件放进自己的 Gist（不公开列出），正文只留链接，机器人会去取。
    files：[(文件名, 内容)]，文件名的后缀要对（.json / .lean），机器人按后缀找。"""
    if len(body) <= 60000:
        return body
    if not files:
        sys.exit('正文超过 6 万字，写短一点')
    with tempfile.TemporaryDirectory() as t:
        paths = []
        for name, text in files:
            Path(t, name).write_text(text, encoding='utf-8')
            paths.append(str(Path(t, name)))
        out = subprocess.run(['gh', 'gist', 'create', *paths], capture_output=True, text=True)
    if out.returncode:
        sys.exit(f'正文太长，自动放进 Gist 失败：{out.stderr.strip()}。也可以在网页上开 {title} 的 issue，把文件拖进正文作附件'
                 '（GitHub 不收 .lean，先把 Lean 文件改名成 xxx.lean.txt）')
    url = out.stdout.strip().splitlines()[-1]
    print('正文较长，已放进 Gist：', url, file=sys.stderr)
    return f'正文较长，文件放在 Gist：{url}\n'


def issue_number(ref):
    m = re.search(r'(\d+)\s*$', ref.strip().rstrip('/'))
    if not m:
        sys.exit(f'看不出 issue 号：{ref}')
    return int(m.group(1))


def body_result(n):
    """成功的结论不发评论（免得发邮件），机器人把它追加在 issue 正文末尾。
    只在正文最后一次是机器人改的时候才信，取最后一个 desk-result（机器人追加在最末尾）。"""
    owner, name = REPO.split('/')
    query = ('query($o:String!,$r:String!,$n:Int!){repository(owner:$o,name:$r)'
             '{issue(number:$n){body url editor{login}}}}')
    out = subprocess.run(['gh', 'api', 'graphql', '-f', f'query={query}', '-F', f'o={owner}', '-F', f'r={name}',
                          '-F', f'n={n}'], capture_output=True, text=True)
    if out.returncode:
        return None
    try:
        it = json.loads(out.stdout)['data']['repository']['issue'] or {}
    except (ValueError, KeyError, TypeError):
        return None
    if ((it.get('editor') or {}).get('login') or '') not in (BOT, BOT.removesuffix('[bot]')):
        return None
    body = it.get('body') or ''
    if BODY_SEP not in body:
        return None
    # 只看机器人最后追加的那一段：前面是提交者写的，里面的标记不算
    tail = body.rsplit(BODY_SEP, 1)[1]
    m = RESULT.search(tail)
    if not m:
        return None
    return dict(json.loads(m.group(1)), issue=n, url=it.get('url'), text=RESULT.sub('', tail).strip())


def result(n):
    """机器人对 issue n 的结论：出错、被拒在机器人评论里，成功的在 issue 正文末尾；都没有就是 pending。"""
    out = subprocess.run(['gh', 'api', '--paginate', f'repos/{REPO}/issues/{n}/comments'], capture_output=True, text=True)
    if out.returncode:
        sys.exit(out.stderr.strip() or 'gh 失败：先运行 gh auth login')
    comments = json.loads(re.sub(r'\]\s*\[', ',', out.stdout.strip()) or '[]')
    found = last = None
    for c in comments:
        if (c.get('user') or {}).get('login') != BOT:   # 只信机器人，别人在评论里写的不算
            continue
        last = c
        m = RESULT.search(c.get('body') or '')
        if m:
            found = dict(json.loads(m.group(1)), issue=n, url=c.get('html_url'),
                         text=RESULT.sub('', c['body']).strip())
    if found:
        return found
    quiet = body_result(n)
    if quiet:
        return quiet
    if last:   # 旧 issue 或别的流程的回复，没有 JSON：原样给出，让人或 Agent 自己读
        return dict(status='unknown', issue=n, url=last.get('html_url'), text=(last.get('body') or '').strip())
    return dict(status='pending', issue=n)


def status(ref, wait=False, timeout=3600):
    n = issue_number(ref)
    end = time.time() + timeout
    r = result(n)
    while wait and r['status'] == 'pending' and time.time() < end:
        time.sleep(30)    # Lean 检查一般要几分钟到半小时
        r = result(n)
    print(json.dumps(r, ensure_ascii=False))
    return EXIT.get(r['status'], 1)


def submit(title, body, files, wait):
    url = gh('--title', title, body=fit(body, files, title))
    if wait:
        sys.exit(status(url, wait=True))


def fname(pid):
    """编号做文件名：旧编号 math/0207208 的斜杠换成短横线。"""
    return pid.replace('/', '-')


def read_arg(x):
    """参数是存在的文件就读文件，否则当作文字本身。"""
    return Path(x).read_text(encoding='utf-8') if Path(x).is_file() else x


def checker():
    """本地检查器：优先用 clone 里的 tools/lean_check.py（能编译）；单独下载的 desk.py 就从网站取一份，只做文本守卫。"""
    root = Path(os.environ.get('PAPER_DESK_ROOT') or ROOT)
    local = root / 'tools' / 'lean_check.py'
    if local.is_file() and (root / 'lean' / 'lakefile.toml').is_file():
        path, full = local, True
    else:
        path = Path(tempfile.mkdtemp()) / 'lean_check.py'
        path.write_text(fetch('tools/lean_check.py'), encoding='utf-8')
        full = False
    spec = importlib.util.spec_from_file_location('desk_lean_check', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    has_lake = subprocess.run(['sh', '-c', 'command -v lake'], capture_output=True).returncode == 0
    return mod, full and has_lake, ('' if full else '没有在本仓库的 clone 里运行') or ('' if has_lake else '没有装 Lean（找不到 lake）')


def lean_check(a):
    """和 CI 一样的检查，用临时编号 A0 / S0，检查完删掉临时文件。"""
    kind = a[0] if a else ''
    if kind == 'formalise':
        need(len(a) == 3, 'lean-check formalise <meta.json> <claims.lean>')
        meta = json.loads(Path(a[1]).read_text(encoding='utf-8'))
        src = Path(a[2]).read_text(encoding='utf-8')
        claims = [c.get('name') for c in meta.get('claims', [])]
        mods, goal = [], None
    elif kind in ('prove', 'refute', 'equiv'):
        ids = a[1:-1]
        need(len(ids) == (2 if kind == 'equiv' else 1) and all(CLAIM.match(i) for i in ids),
             f'lean-check {kind} ' + ('A<n>.claim_k A<m>.claim_j' if kind == 'equiv' else 'A<n>.claim_k') + ' <proof.lean>')
        src = Path(a[-1]).read_text(encoding='utf-8')
        goal = (f'Audit.{ids[0]} ↔ Audit.{ids[1]}' if kind == 'equiv'
                else f'¬ Audit.{ids[0]}' if kind == 'refute' else f'Audit.{ids[0]}')
        mods = sorted({'Audit.' + i.split('.')[0] for i in ids})
    else:
        sys.exit('用法：python3 desk.py lean-check formalise|prove|refute|equiv …（见 python3 desk.py --help）')
    lc, can_compile, why = checker()
    problems = lc.guard(src, allowed_audit=set(mods))
    if goal and not re.search(r'(?m)^\s*theorem\s+solution\b', lc.split_imports(src)[1]):
        problems.append('正文里要有 theorem solution : <目标> := …')
    if kind == 'formalise' and (not claims or any(not re.fullmatch(r'claim_\d+', str(c)) for c in claims)):
        problems.append('JSON 里的命题名必须是 claim_1、claim_2 …')
    if problems or not can_compile:
        r = dict(ok=not problems, compiled=False, errors=problems)
        if not problems:
            r['note'] = f'文本守卫通过；{why}，跳过了编译、类型和公理检查'
        print(json.dumps(r, ensure_ascii=False, indent=1))
        sys.exit(0 if not problems else 1)
    for m in mods:
        if not lc.module_path(m).is_file():
            sys.exit(f'本地没有 {m}：先 git pull 拿到主分支上的形式化')
    tmp = [lc.module_path('Audit.A0' if kind == 'formalise' else 'Sub.S0')]
    tmp.append(lc.LEAN / '.check' / (('Audit.A0' if kind == 'formalise' else 'Sub.S0').replace('.', '_') + '.lean'))
    try:
        r = lc.check_formalisation(0, src, claims) if kind == 'formalise' else lc.check_solution(0, goal, src, mods)
    finally:
        for f in tmp:
            f.unlink(missing_ok=True)
    r.pop('source', None)
    r['compiled'] = True
    if r.get('fault'):
        r['note'] = '编译超时或本地环境出错，不一定是文件的问题'
    print(json.dumps(r, ensure_ascii=False, indent=1))
    sys.exit(0 if r.get('ok') else 2 if r.get('fault') else 1)


def main():
    a = sys.argv[1:]
    wait = '--wait' in a
    timeout = int(a[a.index('--timeout') + 1]) if '--timeout' in a else 3600
    if '--timeout' in a:
        del a[a.index('--timeout'):a.index('--timeout') + 2]
    a = [x for x in a if x != '--wait']
    if not a or a[0] in ('-h', '--help'):
        print(__doc__); return
    if a[0] == 'tasks':
        tasks(a[1:])
    elif a[0] == 'todo':
        todo(a[1:])
    elif a[0] == 'prompt' and a[1:] in (['leads'], ['tasks']):
        print(fetch('prompt/tasks-zh.md'))
    elif a[0] == 'prompt':
        print(f'论文：https://arxiv.org/abs/{a[1]}\n')
        print(fetch('prompt/lean-zh.md'))
        return
        c = get('claims.json').get(a[1], {})
        check = c.get('check') or c.get('check_for')
        if check:
            print('\n## 这是交叉复核\n\n之前有人认为下面这些结论有错。照常独立审计全文；'
                  '对下面每一条都必须在 claims 里给出 pass 或 fail，label 照抄，脚本按原文定义自己重写，不要照搬别人的：\n')
            print('\n'.join(f'- {l}' for l in check))
    elif a[0] == 'claim':
        pid = a[1]
        claims = get('claims.json')
        if pid == '--topic':
            rows = [t['id'] for t in free(claims, me()) if t.get('topic') == a[2]]
            if not rows:
                sys.exit(f'方向 {a[2]} 没有可领取的论文了')
            pid = rows[0]
            print('领取', pid, '（交叉复核）' if pid in claims else '')
        elif pid in claims and claims[pid]['status'] != 'check':
            sys.exit(f'{pid} 已被领取或已审完')
        gh('--title', f'claim {pid}', body=f'领取 https://arxiv.org/abs/{pid} 进行审计。')
    elif a[0] == 'check':
        check(a[1])
    elif a[0] == 'formalise':
        need(len(a) in (3, 4), 'formalise <arXiv 编号> <meta.json> [claims.lean]')
        pid, meta = a[1], Path(a[2]).read_text(encoding='utf-8')
        if not json.loads(meta).get('claims'):   # 全部跳过：只交 JSON
            need(len(a) == 3, '全部跳过（claims 为空）时不要带 Lean 文件')
            body = f'Lean 形式化（全部跳过）：https://arxiv.org/abs/{pid}\n\n```json\n{meta.strip()}\n```\n'
            submit(f'formalise {pid}', body, [(f'{fname(pid)}.json', meta)], wait)
        else:
            need(len(a) == 4, 'formalise <arXiv 编号> <meta.json> <claims.lean>')
            lean = Path(a[3]).read_text(encoding='utf-8')
            body = f'Lean 形式化：https://arxiv.org/abs/{pid}\n\n```json\n{meta.strip()}\n```\n```lean\n{lean.strip()}\n```\n'
            submit(f'formalise {pid}', body, [(f'{fname(pid)}.json', meta), (f'{fname(pid)}.lean', lean)], wait)
    elif a[0] == 'review':
        need(len(a) == 3 and FORM.match(a[1]), 'review A<n> <review.json>')
        text = Path(a[2]).read_text(encoding='utf-8')
        if not isinstance(json.loads(text).get('claims'), dict):
            sys.exit('review.json 要是 {"claims": {"claim_1": {"verdict": "ok", "checklist": {...}, "note": "..."}}}')
        submit(f'review {a[1]}', f'```json\n{text.strip()}\n```\n', [(f'{a[1]}-review.json', text)], wait)
    elif a[0] in ('prove', 'refute', 'equiv'):
        ids = a[1:-1]
        need(len(ids) == (2 if a[0] == 'equiv' else 1) and all(CLAIM.match(i) for i in ids) and Path(a[-1]).is_file(),
             a[0] + (' A<n>.claim_k A<m>.claim_j' if a[0] == 'equiv' else ' A<n>.claim_k') + ' <proof.lean>')
        lean = Path(a[-1]).read_text(encoding='utf-8')
        if not re.search(r'(?m)^\s*theorem\s+solution\b', lean):
            sys.exit('Lean 文件里要有 theorem solution : <目标> := …（目标见 docs/LEAN_PROCESS.md「第三段」）')
        submit(f'{a[0]} {" ".join(ids)}', f'```lean\n{lean.strip()}\n```\n', [(f'{ids[0]}-{a[0]}.lean', lean)], wait)
    elif a[0] == 'misformal':
        need(len(a) >= 3 and CLAIM.match(a[1]), 'misformal A<n>.claim_k <说明.md 或一句话>')
        submit(f'misformal {a[1]}', read_arg(' '.join(a[2:])), [], wait)
    elif a[0] == 'status':
        need(len(a) == 2, 'status <issue 号或链接> [--wait] [--timeout 秒]')
        sys.exit(status(a[1], wait, timeout))
    elif a[0] == 'lean-check':
        lean_check(a[1:])
    elif a[0] == 'submit':
        sys.exit('Python 审计提交已于 2026-12-10 停收，只收 Lean：用 python3 desk.py prompt <arXiv 编号> 看 Lean 提示词，'
                 '形式化后开标题为 formalise <arXiv 编号> 的 issue。')
        pid, path = a[1], a[2]
        if not check(path):
            sys.exit('本地复跑没通过，未提交')
        d = json.loads(Path(path).read_text(encoding='utf-8'))
        if d.get('paper') != pid:
            sys.exit(f'result.json 里的 paper 是 {d.get("paper")}，与 {pid} 不符')
        body = f'审计结果：https://arxiv.org/abs/{pid}\n\n```json\n{json.dumps(d, ensure_ascii=False, indent=1)}\n```\n'
        if len(body) > 60000:
            # issue 正文上限 65536 字：放进自己的 Gist（不公开列出），正文只留链接，机器人会去取
            out = subprocess.run(['gh', 'gist', 'create', '--filename', f'{fname(pid)}.json', path], capture_output=True, text=True)
            if out.returncode:
                sys.exit(f'结果太大，自动放进 Gist 失败：{out.stderr.strip()}。'
                         f'也可以在网页上开 submit {pid} 的 issue，把 {path} 拖进正文作附件')
            url = out.stdout.strip().splitlines()[-1]
            body = f'审计结果：https://arxiv.org/abs/{pid}\n\n结果较大，放在 Gist：{url}\n'
            print('结果较大，已放进 Gist：', url)
        gh('--title', f'submit {pid}', body=body)
    elif a[0] == 'add':
        pid = re.sub(r'v\d+$', '', re.sub(r'^.*abs/', '', a[1]))
        gh('--title', f'add {pid}', body=' '.join(a[2:]))
    else:
        print(__doc__)


if __name__ == '__main__':
    main()
