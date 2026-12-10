"""论文审计台命令行（单文件，不用 clone 仓库；需要 python3 和已登录的 gh）。
下载：curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py
  python3 tools/desk.py tasks [--topic 方向] [--limit 20] [--search 关键词]   列出可领取的论文（等交叉复核的排在前面）
  python3 tools/desk.py claim <arXiv 编号>                     领取一篇（开一个 issue，机器人自动登记）
  python3 tools/desk.py claim --topic <方向>                   在某个方向里自动领下一篇
  方向：seq 序列与密码函数 · code 编码理论 · graph 图论与组合 · nt 数论与代数 · alg 算法与复杂度 · other 其他数学
  python3 tools/desk.py prompt <arXiv 编号>                    打印 Lean 形式化提示词
  python3 tools/desk.py formalise <arXiv 编号> <meta.json> <claims.lean>   交 Lean 形式化（开 formalise issue）
  （Python 审计提交 submit/check 已于 2026-12-10 停收）
  python3 tools/desk.py add <arXiv 编号> [为什么值得审]         推荐一篇没人审过的论文进待领池（机器人查重）"""
import json, os, re, subprocess, sys, tempfile, urllib.request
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
    print(out.stdout.strip())


def me():
    out = subprocess.run(['gh', 'api', 'user', '--jq', '.login'], capture_output=True, text=True)
    return out.stdout.strip()


def free(claims, user=''):
    """可领取的论文：等交叉复核的（自己没审过）在前，没人审过的在后。"""
    def ok(t):
        c = claims.get(t['id'])
        return not c or (c['status'] == 'check' and user not in c.get('auditors', []))
    rows = [t for t in get('tasks.json') if ok(t)]
    # 交叉复核优先，其余按引用数从高到低（知名论文有赏金）
    return sorted(rows, key=lambda t: (claims.get(t['id'], {}).get('status') != 'check', -(t.get('citations') or 0)))


def tasks(argv):
    limit = int(argv[argv.index('--limit') + 1]) if '--limit' in argv else 20
    q = argv[argv.index('--search') + 1].lower() if '--search' in argv else ''
    tp = argv[argv.index('--topic') + 1] if '--topic' in argv else ''
    claims = get('claims.json')
    rows = [t for t in free(claims, me()) if q in ((t.get('title') or '') + (t.get('field') or '')).lower() and (not tp or t.get('topic') == tp)]
    print(f'可领取 {len(rows)} 篇（标「复核」的是交叉复核，优先做）：')
    for t in rows[:limit]:
        tag = '复核' if t['id'] in claims else '    '
        cites = t.get('citations') or 0
        bounty = '赏金×3' if cites >= 100 else '赏金×2' if cites >= 50 else ''
        print(f"{t['id']:12} {tag} {bounty:6} 引用{cites:<5} {(t.get('field') or '')[:16]:16} {(t.get('title') or '')[:70]}")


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


def main():
    a = sys.argv[1:]
    if not a or a[0] in ('-h', '--help'):
        print(__doc__); return
    if a[0] == 'tasks':
        tasks(a[1:])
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
        pid, meta, lean = a[1], Path(a[2]).read_text(encoding='utf-8'), Path(a[3]).read_text(encoding='utf-8')
        json.loads(meta)
        body = f'Lean 形式化：https://arxiv.org/abs/{pid}\n\n```json\n{meta.strip()}\n```\n```lean\n{lean.strip()}\n```\n'
        if len(body) > 60000:
            # issue 正文上限 65536 字：两个文件放进自己的 Gist（不公开列出），正文只留链接，机器人会去取
            with tempfile.TemporaryDirectory() as t:
                files = [Path(t, f'{pid}.json'), Path(t, f'{pid}.lean')]
                files[0].write_text(meta, encoding='utf-8')
                files[1].write_text(lean, encoding='utf-8')
                out = subprocess.run(['gh', 'gist', 'create', *map(str, files)], capture_output=True, text=True)
            if out.returncode:
                sys.exit(f'正文太长，自动放进 Gist 失败：{out.stderr.strip()}。也可以在网页上开 formalise {pid} 的 issue，'
                         f'把 {a[2]} 和 {a[3]} 拖进正文作附件（GitHub 不收 .lean，先把 Lean 文件改名成 claims.lean.txt）')
            url = out.stdout.strip().splitlines()[-1]
            body = f'Lean 形式化：https://arxiv.org/abs/{pid}\n\n正文较长，JSON 和 Lean 文件放在 Gist：{url}\n'
            print('正文较长，已放进 Gist：', url)
        gh('--title', f'formalise {pid}', body=body)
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
            out = subprocess.run(['gh', 'gist', 'create', '--filename', f'{pid}.json', path], capture_output=True, text=True)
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
