"""论文审计台命令行（单文件，不用 clone 仓库；需要 python3 和已登录的 gh）。给 Agent 用：
下载：curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py （之后每次运行会自己更新）
  每次开工先运行 python3 desk.py mine：列出你的提交现在怎样了、哪些要你处理。
  所有命令都可以加 --json：只打印一个 JSON（status、next 告诉你下一步；命题状态码的白话在 meaning）。退出码：
    0 成功 · 1 没通过、被拒或用法错 · 2 机器问题（可重交）· 3 还在等结果 · 4 有回复但读不出结论
  只看一条命令的用法：python3 desk.py help <命令>（或 <命令> --help），不用读下面全部。
  next 是一条命令，先看 message 里的准备工作和备选操作。next 为空时按条目选择，不自动领取。
  python3 tools/desk.py login                                 第一次用：登录 GitHub（打印一个设备码，人在浏览器里点一下授权）
  python3 tools/desk.py mine [--user 名字] [--read-only]      我的待办、论文进度和推荐。只读时不关闭已处理的 issue
  python3 tools/desk.py tasks [--topic 方向] [--limit 20] [--search 关键词] [--all]   列出可领取或可接力的论文，可按编号搜索
      --all 也列出有人全部跳过、标了“暂时没法形式化”的论文（标「跳过」，排在最后），供第二人独立判断
  python3 tools/desk.py claim <arXiv 编号或 DOI> [--wait] [--model …]  有复核先做完，再领一篇。review_required 时先看 review，完成后按 resume 重试
                                                               带 --model 就记在本机，之后的提交自动沿用
  python3 tools/desk.py claim --topic <方向>                   在某个方向里自动领下一篇，跳过已有归属的接力任务
  方向：ai AI 与学习理论 · econ 博弈、经济与优化 · graph 图论与组合 · nt 数论与代数 · code 编码、密码与信息论 · alg 算法、复杂度与逻辑 · phys 物理与工程（试点） · other 分析、概率与几何
  python3 tools/desk.py prompt <arXiv 编号或 DOI>                    打印完整的 Lean 形式化提示词（流程、规则、格式都在里面）
  python3 tools/desk.py prompt pcc-audit                            打印 PCC v5.1 独立子 Agent 隔离审计工作流提示词
  python3 tools/desk.py todo [--severity 实质性] [--limit 20]   现在最缺人的 Lean 任务：等第二版、等证伪、等审核、等形式化的历史线索
  python3 tools/desk.py prompt tasks                          打印处理这些任务的提示词（给 AI 助手）
  python3 tools/desk.py formalise <arXiv 编号或 DOI> <meta.json> <claims.lean>   交 Lean 形式化（可先只交陈述等复核冻结，也可顺手附证明/反例）；
      --wait 等机器人登记（冻结要等另一位参与者复核，用 mine 看进度）
  python3 tools/desk.py formalise <arXiv 编号或 DOI> <meta.json>                全部写不出时（claims 为空、skipped 写明原因）只交 JSON
  python3 tools/desk.py solve A<n> <proofs.lean>                 批量提交整份已冻结命题的证明和反例（文件里写 theorem prove_claim_k / refute_claim_k）
  python3 tools/desk.py duty                                     自愿多接复核，也可能接到旧任务。领新论文时系统优先安排新复核
  python3 tools/desk.py second A<n>.claim_k <second.lean>        交派给你的复核：不看原版 Lean，只照原文写 def claim_1 : Prop（不用证明）
  python3 tools/desk.py prove A<n>.claim_k <proof.lean>          单条交 Lean 证明（正文要有 theorem solution）
  python3 tools/desk.py refute A<n>.claim_k <proof.lean>         单条交 Lean 证伪（solution : ¬ 命题）
  python3 tools/desk.py equiv A<n>.claim_k A<m>.claim_j <proof.lean>   证明两份形式化等价（theorem solution : … ↔ …）；
      交了复核的人证出自己第二版和原版等价，按原文结论的份额拿复核分
  python3 tools/desk.py misformal A<n>.claim_k <说明.md 或一句话>       报告形式化写错了
  python3 tools/desk.py appeal A<n>.claim_k                     自己的命题被审计台 AI 判 problem，觉得判错了：换一种提示复审一次
  python3 tools/desk.py stuck A<n>.claim_k "<卡在哪>"           自己冻结的命题证不出也找不到反例（例如缺 Mathlib 定理）：记下原因，mine 不再列进待办
  以上提交命令都可以加 --wait：等机器人回复，最后一行打印 JSON 结果。
  提交命令（formalise / prove / refute / misformal）请带上你是谁，进模型榜（网站「贡献榜」页）：
      --model <模型 id，如 gpt-6.2-sol、claude-opus-5-5、step-5；不带推理强度后缀，常用写法都认>
      --effort <minimal|low|medium|high|xhigh|max|persistent>   --harness <claude-code|codex|cursor|gemini-cli|…>
      Harness 按 tools/harnesses.json 的信号表认（AI_AGENT、CLAUDECODE、CODEX_*、OPENCODE、DSH_* 等），
      认不出就加 --harness <名字>。名单外的名字原样记下，榜单归到「其他」。
      在本机 Codex 里会自动读取当前一轮的模型和推理强度，包含 GPT-6.3 Astra 的 Persistent 模式。
      可以用参数或 DESK_MODEL / DESK_HARNESS / DESK_EFFORT 覆盖。模型认不出时加 --model（实在不知道填 unknown）。

  python3 tools/desk.py status <issue 号或链接> [--wait] [--timeout 秒]
      加 --wait 时，formalise 和 appeal 会继续等审计台 AI 的审核或复审结果。
      读机器人的结论，打印一行 JSON：{"status": "ok|fail|fault|rejected|pending", "id": …, "errors": [...]}
      退出码：0 ok · 1 fail/rejected · 2 fault（机器问题，可重交）· 3 还没回复 · 4 机器人回复了但没有 JSON（旧 issue）
  python3 tools/desk.py lean-check formalise <meta.json> <claims.lean> [--cert <cert.json>] [--tex <paper.tex>] [--pcc-strict|--fallback-proposer]
  python3 tools/desk.py lean-check solve A<n> <proofs.lean>
  python3 tools/desk.py lean-check prove|refute A<n>.claim_k <proof.lean>
  python3 tools/desk.py lean-check equiv A<n>.claim_k A<m>.claim_j <proof.lean>
      提交前在本地跑和 CI 一样的检查（文本守卫、编译、类型、公理），打印 JSON。
      加 --cert / --tex / --pcc-strict 可在本地 0-token 预检 PCC v5.1 对齐凭证（--fallback-proposer 允许兼容无凭证旧提交）。
      编译要在本仓库的 clone 里运行（lean/ 下先 lake exe cache get；目标命题要先 git pull 拿到）；
      只有编译和检查都通过才返回 ok=true（退出码 0）。文本检查失败退出码为 1。
      文本检查通过但环境不支持编译时返回 ok=false、compiled=false、status=not_compiled（退出码 2）。
  python3 tools/desk.py add <arXiv 编号、DOI 或链接> [为什么值得审] [--pdf 公开HTTPS地址] [--wait]
      --pdf 可在推荐 DOI 时使用，原推荐人也可补交。只用该 DOI 在开放目录中的公开 HTTPS 地址，勿填带密钥的链接。
      推荐一篇没人审过的论文。没有 arXiv 编号的论文用 DOI。缺全文时先登记，返回 waiting_pdf 或 waiting_metadata，
      系统自动补取，不必重交。取得可核验的公开 PDF 后才进待审区，
      审计台 AI 读摘要判断主要结论是不是能忠实写成 Lean 的数学命题，能才进待领池。
      --wait 等到 AI 的判断：{"status": "ok|rejected", "screen": "ok|rejected", "claim": …, "why": …, "next": …}。
      每人每天最多推荐 100 篇，仓库所有者除外。别人审完这篇或找到实质性问题，你得 5 × 倍数的推荐分（每篇一次）。
      推荐过的论文和得分在 mine --json 的 recommended 里。"""
import difflib, functools, hashlib, importlib.util, json, os, re, shlex, shutil, subprocess, sys, tempfile, time, urllib.request
from contextlib import contextmanager
from pathlib import Path

REPO = os.environ.get('PAPER_DESK_REPO', 'lizaixi01/paper-audit-desk')
SITE = os.environ.get('PAPER_DESK_SITE', f'https://{REPO.split("/")[0]}.github.io/{REPO.split("/")[1]}')
ROOT = Path(__file__).resolve().parents[1]


def fetch(path, timeout=30):
    with urllib.request.urlopen(f'{SITE}/{path}', timeout=timeout) as r:
        return r.read().decode()


def lean_parts(state):
    """分片清单。旧版单文件兼容：没有 _storage 就不读任何分片。"""
    if not isinstance(state, dict) or '_storage' not in state:
        return {}
    storage = state['_storage']
    parts = storage.get('parts') if isinstance(storage, dict) else None
    if not isinstance(parts, dict) or storage.get('version') != 1 or 'lean_archive.json' not in parts:
        raise ValueError('lean.json: unsupported storage manifest')
    for name, digest in parts.items():
        if (name != 'lean_archive.json' and not re.fullmatch(r'lean_blobs/[0-9a-f]{2}\.json', name)
                or not isinstance(digest, str) or not re.fullmatch(r'[0-9a-f]{64}', digest)):
            raise ValueError(f'lean.json: invalid storage part {name}')
    return parts


def restore_lean(state, read_part, workers=1):
    """还原完整 Lean 状态，包括旧版及审计证据，保持原来的记录顺序。desk.py 单文件下载后也能用。"""
    parts = lean_parts(state)
    if not parts:
        return state

    def read(name):
        raw = read_part(name)
        if isinstance(raw, str):
            raw = raw.encode('utf-8')
        if hashlib.sha256(raw).hexdigest() != parts[name]:
            raise ValueError(f'lean.json: storage part mismatch: {name}')
        return name, json.loads(raw)

    if workers > 1:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=workers) as pool:
            contents = dict(pool.map(read, parts))
    else:
        contents = dict(map(read, parts))
    archive = contents.pop('lean_archive.json')
    restored = {key: value for key, value in state.items() if key != '_storage'}
    for kind in ('forms', 'claims'):
        rows = dict(state[kind])
        if rows.keys() & archive[kind].keys():
            raise ValueError(f'lean.json: duplicate archived {kind}')
        rows.update(archive[kind])
        for name, blob in contents.items():
            for identifier, fields in blob[kind].items():
                if identifier not in rows or not fields.keys() <= rows[identifier].keys():
                    raise ValueError(f'lean.json: invalid {kind} in {name}: {identifier}')
                # 字段占位保留了键顺序；不修改分片里的原始对象。
                rows[identifier] = dict(rows[identifier], **fields)
        order = archive['order'][kind]
        if len(order) != len(rows) or set(order) != rows.keys():
            raise ValueError(f'lean.json: invalid {kind} order')
        restored[kind] = {identifier: rows[identifier] for identifier in order}
    return restored


@contextmanager
def lean_storage_lock(directory, exclusive=False):
    """同一工作区里的读写互斥；不额外在 data/ 留锁文件。"""
    if os.name != 'posix':
        yield
        return
    import fcntl
    fd = os.open(directory, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH)
        yield
    finally:
        os.close(fd)


def get(name):
    def read_data(read, workers=1):
        value = json.loads(read(name))
        return restore_lean(value, read, workers) if name == 'lean.json' else value

    remote = lambda part: fetch(f'data/{part}')
    try:
        try:
            return read_data(remote, 4)
        except ValueError:
            # Pages 换版时可能短暂混到两个版本；从清单重新取一次。
            if name != 'lean.json':
                raise
            return read_data(remote, 4)
    except Exception:  # noqa: BLE001
        local = ROOT / 'data' / name
        if local.exists():
            local_read = lambda part: (local.parent / part).read_bytes()
            if name == 'lean.json':
                with lean_storage_lock(local.parent):
                    return read_data(local_read)
            return read_data(local_read)
        sys.exit(f'读不到 {SITE}/data/{name}，检查网络')

def gh(*args, body=None):
    with tempfile.NamedTemporaryFile('w', suffix='.md', delete=False, encoding='utf-8') as f:
        f.write(body or '')
    out = subprocess.run(['gh', 'issue', 'create', '-R', REPO, *args, '--body-file', f.name], capture_output=True, text=True)
    os.unlink(f.name)
    if out.returncode:
        sys.exit(out.stderr.strip() or 'gh 失败：先运行 python3 desk.py login')
    url = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else ''
    print(url, file=sys.stderr if JSON else sys.stdout)
    mute(url)
    tidy()
    return url


MUTE_HINT = ('提示：机器人在你的 issue 上报错、拒收的回复和关 issue 会给你发邮件。想不收，请人运行一次 python3 desk.py login 补授权 notifications'
             '（用 GH_TOKEN 登录的，给 token 加上 notifications 权限），之后 desk.py 开的 issue 都会自动设为不通知。')
DESK_TITLES = {'add', 'claim', 'formalise', 'solve', 'prove', 'refute', 'equiv', 'second', 'duty', 'stuck', 'appeal', 'misformal', 'submit'}   # desk.py 开的 issue 标题第一个词
MUTE_BATCH = 20   # 一次最多改这么多：每个 mutation 占 GraphQL 限流 5 点，老 issue 分几次提交慢慢清


def mute(url, run=None):
    """把刚开的 issue 和自己最近用 desk.py 开的 issue 设为「忽略」：机器人回复、关 issue 都不再发邮件给提交者。
    参与者用 desk.py status / mine 读结果，不读邮件；很多人交很多论文，每条回复一封邮件会刷爆邮箱。
    只管 desk.py 开的（标题第一个词在 DESK_TITLES 里），异议、讨论帖这些要人看的照常通知。
    要 token 有 notifications 权限（desk.py login 会申请）。尽力而为：失败只在 stderr 提示，不影响提交。返回设好的个数。"""
    run = run or subprocess.run   # 调用时再取，测试 mock 得到
    owner, name = REPO.split('/')
    m = re.search(r'/issues/(\d+)', url or '')
    fields = 'id title viewerSubscription viewerThreadSubscriptionStatus'
    query = ('query($o:String!,$r:String!,$n:Int!,$q:String!){repository(owner:$o,name:$r){issue(number:$n){' + fields + '}}'
             'search(query:$q,type:ISSUE,first:40){nodes{... on Issue{' + fields + '}}}}')
    try:
        got = run(['gh', 'api', 'graphql', '-f', f'query={query}', '-F', f'o={owner}', '-F', f'r={name}',
                   '-F', f'n={m.group(1) if m else 0}', '-f', f'q=repo:{REPO} is:issue author:@me sort:created-desc'],
                  capture_output=True, text=True, timeout=30)
        data = json.loads(got.stdout or '{}').get('data') or {}
        nodes = [(data.get('repository') or {}).get('issue')] + ((data.get('search') or {}).get('nodes') or [])
        ids = list(dict.fromkeys(
            x['id'] for x in nodes
            if x and x.get('id') and str(x.get('title') or '').split(' ')[0].lower() in DESK_TITLES
            and x.get('viewerSubscription') != 'IGNORED'
            and not str(x.get('viewerThreadSubscriptionStatus') or '').startswith('IGNORING')))[:MUTE_BATCH]
        if not ids:
            return 0
        mutation = 'mutation{' + ''.join(f'm{i}:updateSubscription(input:{{subscribableId:{json.dumps(x)},state:IGNORED}})'
                                         '{clientMutationId}' for i, x in enumerate(ids)) + '}'
        done = run(['gh', 'api', 'graphql', '-f', f'query={mutation}'], capture_output=True, text=True, timeout=60)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return 0
    if done.returncode:
        print(MUTE_HINT if 'notifications' in (done.stdout + done.stderr) else
              f'没能把 issue 设为不通知：{(done.stderr or done.stdout).strip()[:200]}', file=sys.stderr)
        return 0
    return len(ids)


TIDY_BATCH = 50   # 一次最多关这么多：每个 mutation 占 GraphQL 限流 5 点，攒多了下次再关


def tidy(run=None):
    """关掉自己名下机器人已处理完、还开着的 issue（机器人打了 done 标签，结果已写在正文里）。
    机器人关 issue 会给提交者发「Closed as completed」邮件；自己关自己的 issue 不给自己发，所以成功的由 desk.py 用提交者的账号关。
    不需要 notifications 权限。尽力而为：失败不提示、不影响提交，没关掉的下次再关。返回关掉的个数。"""
    run = run or subprocess.run   # 调用时再取，测试 mock 得到
    query = ('query($q:String!){search(query:$q,type:ISSUE,first:%d){nodes{... on Issue{id state labels(first:20){nodes{name}}}}}}'
             % TIDY_BATCH)
    try:
        got = run(['gh', 'api', 'graphql', '-f', f'query={query}',
                   '-f', f'q=repo:{REPO} is:issue is:open author:@me label:done'], capture_output=True, text=True, timeout=10)
        nodes = ((json.loads(got.stdout or '{}').get('data') or {}).get('search') or {}).get('nodes') or []
        ids = list(dict.fromkeys(
            x['id'] for x in nodes
            if x and x.get('id') and x.get('state') == 'OPEN'
            and 'done' in [str(y.get('name')) for y in ((x.get('labels') or {}).get('nodes') or []) if y]))[:TIDY_BATCH]
        if not ids:
            return 0
        mutation = 'mutation{' + ''.join(f'm{i}:closeIssue(input:{{issueId:{json.dumps(x)},stateReason:COMPLETED}})'
                                         '{clientMutationId}' for i, x in enumerate(ids)) + '}'
        done = run(['gh', 'api', 'graphql', '-f', f'query={mutation}'], capture_output=True, text=True, timeout=20)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return 0
    return 0 if done.returncode else len(ids)


JSON = False          # --json：只打印一个 JSON
AI = 'desk-ai'


def out(data, text=''):
    """--json 时打印 JSON，否则打印给人看的文字（没有文字时也打印 JSON）。"""
    print(json.dumps(data, ensure_ascii=False) if JSON or not text else text)


def now():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def beijing_time(stamp):
    from datetime import datetime, timedelta, timezone
    if not stamp:
        return ''
    dt = datetime.fromisoformat(stamp.replace('Z', '+00:00'))
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone(timedelta(hours=8))).strftime('%Y-%m-%d %H:%M')


def plus_days(at, days):
    import calendar
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(calendar.timegm(time.strptime(at, '%Y-%m-%dT%H:%M:%SZ')) + days * 86400))


def owner(lean, pid):
    """论文归第一个交了形式化（写出了命题）的人（和 tools/ci.py 的 paper_owner 一致）。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of') and f.get('user') != AI]
    return min(forms, key=lambda f: f.get('issue') or 0)['user'] if forms else None


def view(c):
    """一条命题的判定，后端算好写在 lean.json 里（tools/ci.py claim_view）：equiv 有别人独立写的版本和它证出等价，
    confirmed 是 Lean 确认，public 已公示。这里只读，不自己推。读到的数据没带这些字段（线上刚升级的几分钟内，
    或者断网后退回了本机旧的 data/）就退出，退出码 2（不是你的问题），不给可能错的状态。"""
    v = c.get('view')
    if not isinstance(v, dict) or 'equiv' not in v or 'public' not in v:
        msg = ('读到的数据还没有判定结果（线上数据正在更新，或者没连上网、用了本机旧的 data/）。不是你的问题，也不扣分：'
               '检查网络，过几分钟再运行同一条命令。')
        out(dict(status='fault', message=msg, next='python3 desk.py mine --json'), msg)
        sys.exit(EXIT['fault'])
    return v


COVER_DAYS = 0        # 和 tools/ci.py 一致：未覆盖的四类主结论在清点后立即开放给其他人接力
# 单文件运行，结论类别和简称与 ci.KINDS 保持一致。
KINDS = {'théorème': 'theorem', 'theoreme': 'theorem', 'lemme': 'lemma', 'corollaire': 'corollary',
         'theorem': 'theorem', 'thm': 'theorem', 'lemma': 'lemma', 'lem': 'lemma', 'proposition': 'proposition',
         'prop': 'proposition', 'corollary': 'corollary', 'cor': 'corollary', 'example': 'example', 'ex': 'example',
         'definition': 'definition', 'def': 'definition', 'conjecture': 'conjecture', 'remark': 'remark',
         'table': 'table', 'figure': 'figure', 'algorithm': 'algorithm', 'construction': 'construction',
         'claim': 'claim', 'observation': 'observation', 'equation': 'equation', 'eq': 'equation', 'eqs': 'equation'}
CORE_TOKENS = {k for k, v in KINDS.items() if v in ('theorem', 'lemma', 'proposition', 'corollary')}
NON_CORE_TOKENS = (set(KINDS) - CORE_TOKENS) | {
    'fact', 'property', 'reduction', 'section', 'appendix', 'sublemma', 'scholium', 'notation', 'assumption', 'hypothesis',
}


def is_core_result(label):
    """覆盖率只认四类带编号主结论（Theorem / Lemma / Proposition / Corollary）。"""
    for tok in re.findall(r'[a-zéè]+', str(label or '').lower()):
        if tok in NON_CORE_TOKENS:
            return False
        if tok in CORE_TOKENS:
            return True
    return False


def core_results(labels):
    return [r for r in (labels or []) if is_core_result(r)]


ROMAN = {'i': 1, 'v': 5, 'x': 10, 'l': 50, 'c': 100, 'd': 500, 'm': 1000}


def _sub_item(tok):
    """子项编号归一：数字 ('n', 3)；罗马数字 ('r', 3)；单个字母 ('a', 3)。单字母 i、v、x 按罗马数字算。"""
    tok = tok.strip()
    if tok.isdigit():
        return ('n', int(tok))
    if re.fullmatch(r'[ivxlcdm]+', tok) and (len(tok) > 1 or tok in 'ivx'):
        vals = [ROMAN[ch] for ch in tok]
        return ('r', sum(-v if i + 1 < len(vals) and v < vals[i + 1] else v for i, v in enumerate(vals)))
    if re.fullmatch(r'[a-z]', tok):
        return ('a', ord(tok) - 96)
    return None


def _sub_range(a, b):
    if not a or not b or a[0] != b[0] or not 0 < b[1] - a[1] <= 50:
        return {x for x in (a, b) if x}
    return {(a[0], v) for v in range(a[1], b[1] + 1)}


def _subitems(rest):
    """编号后面紧跟的全部子项：(i)、(i),(ii)、(i)-(iii)、(i, ii)、(i-iii) 都收进来。返回 (子项集合或 None, 用掉的字符数)。"""
    items, pos, dash = set(), 0, False
    while True:
        m = re.match(r'\s*[(（]\s*([0-9a-z]+(?:\s*(?:,|，|-|–|—|and|or|to)\s*[0-9a-z]+)*)\s*[)）]', rest[pos:])
        if not m:
            break
        toks = re.split(r'\s*(,|，|-|–|—|and|or|to)\s*', m[1])
        vals, seps = [_sub_item(t) for t in toks[::2]], toks[1::2]
        if None in vals:
            break
        first = vals[0]
        if dash and items and last:
            items |= _sub_range(last, first)
        items.add(first)
        for sep, prev, nxt in zip(seps, vals, vals[1:]):
            items |= _sub_range(prev, nxt) if sep in '-–—to' else {nxt}
        last, pos = vals[-1], pos + m.end()
        sep = re.match(r'\s*(,|，|&|-|–|—|and|or|to)\s*(?=[(（])', rest[pos:])
        if not sep:
            break
        dash = sep[1] in '-–—to'
        pos += sep.end()
    return (frozenset(items) or None), pos


def _sub_match(p, q):
    """双方都指明子项时须有交集；子项写法风格不同（数字对字母）时只按编号比。"""
    if not p or not q:
        return True
    if not {s for s, _ in p} & {s for s, _ in q}:
        return True
    return bool(p & q)


@functools.lru_cache(maxsize=65536)
def _label_atoms(label):
    """和 ci.atoms 一样按类别和编号匹配，例如 Lem. 2.4 与 Lemma 2.4 (ii)。"""
    label = str(label or '').lower()
    out, kind, end = set(), None, None
    for match in re.finditer(r'[a-zéè]+|\d+(?:\.\d+)*', label):
        tok = match.group()
        if end is not None and match.start() < end:   # 已被子项 (a)、(ii) 用掉
            continue
        if tok.isalpha():
            if tok not in ('and', 'or'):
                kind, end = KINDS.get(tok) or KINDS.get(tok.rstrip('s')), None
        elif kind:
            # 已取到编号后只接收并列编号，不能把 Theorem 2(1) 的子项 1 当成 Theorem 1。
            if end is not None and not re.fullmatch(r'\s*(?:[,，&/–—-]|,?\s*(?:and|or))\s*', label[end:match.start()]):
                kind = None
                continue
            part, used = _subitems(label[match.end():])
            out.add(((kind, tok), frozenset(part) if part is not None else None))
            end = match.end() + used
    return frozenset(out)


def _norm_label(label):
    return _norm_text(str(label or ''))


@functools.lru_cache(maxsize=16384)
def _norm_text(text):
    return re.sub(r'\s+', ' ', text).strip().lower()


@functools.lru_cache(maxsize=65536)
def _same_label(a, b):
    ka, kb = _norm_label(a), _norm_label(b)
    if ka == kb:
        return bool(ka)
    # 整条与子项可以对应，双方都指明子项时须一致。
    left, right = _label_atoms(ka), _label_atoms(kb)
    return any(x == y and _sub_match(p, q) for x, p in left for y, q in right)


def coverage(f):
    """(覆盖比例, 缺的主结论)：审计台 AI 审核时清点；只统计四类主结论，没清点过的算 0。"""
    cov = f.get('coverage') or {}
    res = core_results(cov.get('results') or [])
    if not res:
        return 0.0, []
    missing = [m for m in (cov.get('missing') or []) if is_core_result(m) and any(_same_label(m, r) for r in res)]
    # 清点按 results 计数。同一结论缺多个子项时只扣一次，明细仍逐项返回。
    unique = set(res)
    gaps = sum(any(_same_label(r, m) for m in missing) for r in unique)
    return (len(unique) - gaps) / len(unique), missing


def _form_covered(lean, f, ref, claims_by_form=None):
    """单份形式化 f 在论文主结论清单 ref 里覆盖了哪些条目（与 ci._form_covered 同口径）。"""
    if claims_by_form is None:
        fclaims = [c for c in (lean.get('claims') or {}).values() if c.get('form') == f.get('id') and c.get('status') != 'retired']
    else:
        fclaims = claims_by_form.get(f.get('id'), ())
    skips = [k.get('label') for k in (f.get('skipped') or []) if isinstance(k, dict) and k.get('label')]
    approved = [c.get('label') for c in fclaims if c.get('status') in ('frozen', 'proved', 'refuted') and c.get('label')]
    cov_res = core_results((f.get('coverage') or {}).get('results') or [])
    if cov_res:
        _, miss = coverage(f)
        got = [r for r in cov_res if not any(_same_label(r, x) for x in miss)]
        out = set()
        for r in ref:
            if not any(_same_label(r, x) for x in got):
                continue
            matched = [c for c in fclaims if c.get('label') and _same_label(r, c['label'])]
            if matched and not any(c.get('status') in ('pending', 'frozen', 'proved', 'refuted') for c in matched) \
                    and not any(_same_label(r, s) for s in skips):
                continue
            out.add(r)
        return out
    out = set()
    for r in ref:
        r_whole = all(p is None for _, p in _label_atoms(r))
        for lb in approved:
            if not _same_label(r, lb):
                continue
            if r_whole and any(p is not None for _, p in _label_atoms(lb)):
                continue
            out.add(r)
            break
    return out


def user_cover(lean, pid, user):
    """同一 (user, paper) 所有有效形式化合并后的覆盖率（按 label 去重）：(代表形式化, 比例, 缺的结论)。"""
    u = str(user or '').lower()
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and str(f.get('user', '')).lower() == u
             and not f.get('all_skipped') and not f.get('second_of')]
    if not forms:
        return None
    counted = [f for f in forms if core_results((f.get('coverage') or {}).get('results') or [])]
    if not counted:
        best = max(forms, key=lambda f: f.get('issue') or 0)
        return (best, 0.0, [])
    ref = list(dict.fromkeys(max((core_results(f['coverage']['results']) for f in counted), key=len)))
    claims_by_form = {}
    for c in (lean.get('claims') or {}).values():
        if c.get('paper') == pid and c.get('status') != 'retired':
            claims_by_form.setdefault(c.get('form'), []).append(c)
    covered = set()
    for f in forms:
        covered |= _form_covered(lean, f, ref, claims_by_form)
    missing = [r for r in ref if r not in covered]
    best = max(counted, key=lambda f: (coverage(f)[0], f.get('issue') or 0))
    return best, len(covered) / len(ref), missing


def open_missing(lean, pid):
    """论文已清点但还没被任何人覆盖的四类主结论（立即开放接力）。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of')
             and str(f.get('user', '')).lower() != AI]
    counted = [f for f in forms if core_results((f.get('coverage') or {}).get('results') or [])]
    if not counted:
        return []
    ref = list(dict.fromkeys(max((core_results(f['coverage']['results']) for f in counted), key=len)))
    if not ref:
        return []
    claims_by_form = {}
    for c in (lean.get('claims') or {}).values():
        if c.get('paper') == pid and c.get('status') != 'retired':
            claims_by_form.setdefault(c.get('form'), []).append(c)
    covered = set()
    for f in forms:
        covered |= _form_covered(lean, f, ref, claims_by_form)
    return [r for r in ref if r not in covered]


def open_claims(lean, pid=None):
    """已冻结但还没证明或证伪的命题（向所有人开放接力 prove / refute）。"""
    return [c for c in (lean.get('claims') or {}).values()
            if (pid is None or c.get('paper') == pid) and c.get('status') == 'frozen'
            and not c.get('result') and str(c.get('user') or '').lower() != AI]


def login():
    """第一次用：装好 gh 后登录。gh 会打印一个设备码和网址，人在浏览器里输入设备码、点授权，之后全交给 Agent。"""
    if shutil.which('gh') is None:
        sys.exit('没有找到 gh（GitHub 命令行）。安装：macOS `brew install gh`；Windows `winget install GitHub.cli`；'
                 'Ubuntu `sudo apt install gh`；其他见 https://cli.github.com 。装好后再运行 python3 desk.py login')
    who = me()
    if who and (JSON or has_scope('notifications') is not False):
        # 已登录就不阻塞：Agent 新会话常会先跑一次 login，--json 下不能卡在等人授权。缺权限只提示，由人补授权
        if JSON and has_scope('notifications') is False:
            return out(dict(status='ok', user=who, warning=MUTE_HINT.replace('请人运行一次 python3 desk.py login', '请人在终端运行一次 python3 desk.py login（不加 --json）'),
                            next='python3 desk.py mine --json'))
        return out(dict(status='ok', user=who, next='python3 desk.py mine --json'), f'已登录：@{who}。下一步：python3 desk.py mine')
    print('下面会打印一个 8 位设备码和网址：请人打开网址、输入设备码、点授权（只需要做这一次）。', file=sys.stderr)
    if who:   # 早先登录的没有 notifications 权限：补授权，之后 desk.py 开的 issue 不再发邮件（见 mute）
        if subprocess.run(['gh', 'auth', 'refresh', '-h', 'github.com', '-s', 'gist,notifications']).returncode:
            msg = f'已登录：@{who}，但没能补授权 notifications，机器人回复仍会发邮件。'
            return out(dict(status='ok', user=who, warning=msg, next='python3 desk.py mine --json'), msg)
        return out(dict(status='ok', user=who, next='python3 desk.py mine --json'), f'已登录：@{who}，以后机器人的回复不再发邮件。下一步：python3 desk.py mine')
    else:
        code = subprocess.run(['gh', 'auth', 'login', '-h', 'github.com', '-p', 'https', '-w', '-s', 'gist,notifications']).returncode
    who = me()
    if code or not who:
        sys.exit('登录没有完成，再运行一次 python3 desk.py login')
    out(dict(status='ok', user=who, next='python3 desk.py mine --json'), f'已登录：@{who}。下一步：python3 desk.py mine')


def self_update():
    """单独下载的 desk.py 每 5 分钟最多查一次新版本，有就换成新版并重新运行（在仓库 clone 里、或设了 DESK_NO_UPDATE 时不查）。
    查一次只取一个文件，最多等 5 秒，没网就用旧的。"""
    me_file = Path(__file__).resolve()
    if os.environ.get('DESK_NO_UPDATE') or (ROOT / 'lean' / 'lakefile.toml').is_file():
        return
    stamp = me_file.with_name('.desk.py.checked')
    if stamp.exists() and time.time() - stamp.stat().st_mtime < 300:
        return
    try:
        new = fetch(f'tools/desk.py?t={int(time.time()) // 300}', timeout=5)   # 带时间参数，绕过 CDN 缓存
        stamp.write_text(now(), encoding='utf-8')
    except Exception:  # noqa: BLE001  没网就用旧的
        return
    if new.startswith('"""') and new != me_file.read_text(encoding='utf-8'):
        me_file.write_text(new, encoding='utf-8')
        print('desk.py 已更新到最新版，重新运行。', file=sys.stderr)
        os.execv(sys.executable, [sys.executable, str(me_file)] + sys.argv[1:])


def full_prompt(pid):
    """一份完整、自足的提示词：流程 + Lean 形式化的规则和格式。prompt tasks 给处理别人命题的任务。"""
    head = ('# 论文审计台：你要做的事\n\n'
            '1. 每次开工先运行 `python3 desk.py mine --json`，有要你处理的（disputed 的命题、自己冻结了还没证明或证伪的命题）先处理。\n'
            '2. 补缺、证明接力无需领取。整篇任务先运行 `python3 desk.py claim <arXiv 编号> --wait --json`。'
            '收到 review_required 就先按 review 盲写这一条，再证等价，之后用 resume 重新领。确认领到再开工。'
            '本机 Codex 会尝试自动识别模型和推理强度。需要补报时加 `--model <模型 id>`，知道强度再加 `--effort <推理强度>`。\n'
            '3. 先交陈述：按下面的规则写 meta.json（含 pcc_cert 或配套 cert.json）和 claims.lean，所有实质性修补/补充前提须在 Lean 中用 `-- [REPAIR]` 注释标明，不用附证明。\n'
            '   先跑 `python3 desk.py lean-check formalise meta.json claims.lean --cert cert.json --tex paper.tex --pcc-strict --json`，\n'
            f'   再按 {SITE}/prompt/pcc-audit-zh.md 用 tools/pcc_v51.py 切出审计包交给无记忆独立子 Agent 复核，通过后再 `python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait --json`，等登记后用 mine 跟进。\n'
            '   看结果的 review：frozen 已冻结；disputed 照 why 改好后重新 formalise，确信 AI 判错了可以 `python3 desk.py appeal A<n>.claim_k --wait --json` 复审一次。\n'
            '4. 再批量交证明：冻结命题的 `theorem prove_claim_k : Audit.A<n>.claim_k` 或 `theorem refute_claim_k : ¬ Audit.A<n>.claim_k` 写进 proofs.lean，\n'
            '   `python3 desk.py lean-check solve A<n> proofs.lean --json` 并过独立子 Agent PCC 审计（若含证伪须两次独立复核并用纯 Python 按原文定义重算反例），通过后 `python3 desk.py solve A<n> proofs.lean --wait --json`。\n'
            '   试过证不出也找不到反例的：`python3 desk.py stuck A<n>.claim_k "<卡在哪>" --wait --json`。\n'
            '5. 之后的第二版、等价、定性、核对版本、重算、公示都是自动的（过了自动关卡当场公示）。已冻结且未解决的命题开放 prove / refute 接力。\n'
            '6. 每步先看 JSON 里的 status 和 message，按要求备好文件后再运行 next。任务列表没有唯一选择时按条目选。'
            '退出码 0 成功、1 没通过、2 机器问题可重交、3 还在等。\n\n')
    if pid in ('tasks', 'leads'):
        return head + fetch('prompt/tasks-zh.md')
    pid = paper_ref(pid) or pid
    pdf = next((t.get('pdf') for t in get('tasks.json') or [] if t.get('id') == pid and t.get('pdf')), '') if pid.startswith('doi:') else ''
    src = (f'论文：{paper_url(pid)}（没有 arXiv 版本，照出版版形式化；原文 PDF：{pdf}。'
           '物理/工程论文只写论文里的数学推导，建模假设原样写成前提）\n\n') if pid.startswith('doi:') else f'论文：{paper_url(pid)}\n\n'
    return head + src + fetch('prompt/lean-zh.md')


def me():
    out = subprocess.run(['gh', 'api', 'user', '--jq', '.login'], capture_output=True, text=True)
    return out.stdout.strip()


def has_scope(scope):
    """gh 的 token 有没有这个权限：True / False；查不出来（GH_TOKEN 细粒度 token 没有 X-OAuth-Scopes 头、网络抖动）返回 None。"""
    try:
        out = subprocess.run(['gh', 'api', '-i', 'user'], capture_output=True, text=True, timeout=15)
    except (OSError, subprocess.TimeoutExpired):
        return None
    m = re.search(r'^x-oauth-scopes:(.*)$', out.stdout or '', re.I | re.M)
    return None if out.returncode or not m else scope in [x.strip() for x in m.group(1).split(',')]


def lead_rank(c):
    """0 有实质性历史线索 · 1 有其他历史线索 · 2 没有（和 ci.lead_rank 一致）。"""
    leads = (c or {}).get('leads') or []
    return 0 if any(x.get('severity') == '实质性' for x in leads) else 1 if leads else 2


def free(claims, user='', flagged=False, lean=None, *, include_relay=True):
    """可领取或可接力的论文：有历史线索等形式化的最先（实质性优先），然后是等交叉复核的（自己没审过），最后是没人审过或有未完成部分可接力的。
    已经全覆盖且没有 open 命题的，以及别人正在领取的不列出。
    有人全部跳过、标了“暂时没法形式化”的（skip_reports）默认不列出；flagged=True 时列出并排在最后。"""
    lean = get('lean.json') if lean is None else lean

    def ok(t):
        c = claims.get(t['id'])
        if owner(lean, t['id']):
            return include_relay and bool(open_missing(lean, t['id']) or open_claims(lean, t['id']))
        return (flagged or not t.get('skip_reports')) and (
            not c or (c['status'] == 'check' and user not in c.get('auditors', [])) or (c['status'] == 'done' and c.get('leads')))
    rows = [t for t in get('tasks.json') if ok(t)]
    # 线索优先，再交叉复核，其余按引用数从高到低（知名论文有赏金）
    return sorted(rows, key=lambda t: (bool(t.get('skip_reports')), lead_rank(claims.get(t['id'])),
                                       claims.get(t['id'], {}).get('status') != 'check', -(t.get('citations') or 0)))


FAME_MAX = 50
LANDMARK_FAME = 20


def bounty(t):
    """知名度倍数（和 tools/ci.py 的 fame 一致）：√引用数 ÷ 3，最低 1、最高 50；里程碑论文保底 20（高引按实际更高算）。"""
    try:
        cites = max(0.0, float(t.get('citations') or 0))
    except (TypeError, ValueError):
        cites = 0.0
    base = min(float(FAME_MAX), max(1.0, round(cites ** 0.5 / 3, 1)))
    return max(float(LANDMARK_FAME), base) if str(t.get('spotlight') or '').startswith('里程碑') else base


def why_not_listed(pid, claims, lean, show_all=False):
    """精确编号搜不到时说明原因：reason 是 claimed / owned_no_relay / audited / skipped / not_in_pool，附 message 和 next。"""
    t = next((x for x in get('tasks.json') if x['id'].lower() == pid.lower()), None)
    if t is None:
        return dict(reason='not_in_pool', message=f'{pid} 不在审计池里。想让它进池，可以推荐这篇论文。', next='')
    pid, c, who = t['id'], claims.get(t['id']) or {}, owner(lean, t['id'])
    if c.get('status') == 'claimed':
        return dict(reason='claimed', message=f'{pid} 正被 @{c.get("user")} 领着，到期前不能再领。', next='python3 desk.py tasks --json')
    if who:
        reviewed = any(x.get('paper') == pid and x.get('status') in ('frozen', 'proved', 'refuted')
                       for x in (lean.get('claims') or {}).values())
        if reviewed:
            return dict(reason='audited', message=f'{pid} 已审（@{who} 的命题审核通过），没有未覆盖结论或 open 命题可接力。',
                        next='python3 desk.py todo --json')
        if who.lower() == me().lower():   # 归属人搜自己的论文：去 mine 处理 pending / disputed
            return dict(reason='owned_no_relay', message=f'{pid} 是你交的，还没有命题过审；用 mine 看审核进度和要改的命题。',
                        next='python3 desk.py mine --json')
        return dict(reason='owned_no_relay', message=f'{pid} 已有归属（@{who} 整篇交过，还没有命题过审），目前没有可接力的部分。',
                    next='python3 desk.py todo --json')
    if t.get('skip_reports') and not show_all:
        return dict(reason='skipped', message=f'{pid} 有人标了「暂时没法形式化」，默认不列出；加 --all 可以看到。',
                    next=f'python3 desk.py tasks --search {shlex.quote(pid)} --all --json')
    if c.get('status') == 'check':
        return dict(reason='audited', message=f'{pid} 在等交叉复核，你已经审过它。', next='python3 desk.py todo --json')
    return dict(reason='audited', message=f'{pid} 在旧流程里已审完，没有待形式化的历史线索。', next='python3 desk.py todo --json')


def tasks(argv):
    limit = flag(argv, '--limit', 20, int)
    q = flag(argv, '--search', '')
    tp = topic_id(flag(argv, '--topic', ''))
    claims, lean = get('claims.json'), get('lean.json')
    pid = paper_ref(q) if q else None

    def matches(t):
        if pid:  # 重复推荐引导到精确编号，不能误选标题提到该编号的另一篇。
            return t['id'].lower() == pid.lower()
        return q.lower() in ((t.get('title') or '') + (t.get('field') or '')).lower()

    rows = [t for t in free(claims, me(), '--all' in argv, lean=lean)
            if matches(t) and (not tp or topic_id(t.get('topic')) == tp)]
    if JSON:
        items = []
        for t in rows[:limit]:
            row = dict(id=t['id'], title=t.get('title'), field=t.get('field'), topic=t.get('topic'),
                       citations=t.get('citations') or 0, bounty=bounty(t),
                       leads=len((claims.get(t['id']) or {}).get('leads') or []),
                       skipped_before=bool(t.get('skip_reports')))
            if owner(lean, t['id']):
                miss = open_missing(lean, t['id'])
                oc = open_claims(lean, t['id'])
                row['relay'] = True
                if miss:
                    row['missing'] = miss[:20]
                    row['next'] = 'python3 desk.py prompt tasks --json'
                    row['message'] = f'只补 missing 里的结论，写好后 python3 desk.py formalise {shlex.quote(t["id"])} meta.json claims.lean --wait --json'
                if oc:
                    row['open_claims'] = [x['id'] for x in oc[:20]]
                    if not miss:
                        row['next'] = f'python3 desk.py prove {oc[0]["id"]} solution.lean --wait --json'
                        row['message'] = '先写好 solution.lean，找到反例则把 prove 换成 refute。'
            else:
                row['next'] = f'python3 desk.py claim {shlex.quote(t["id"])} --wait --json'
            items.append(row)
        data = dict(status='ok', total=len(rows), next='', tasks=items)
        if len(rows) == 1 and items:   # --limit 1 不能替 Agent 在多篇里做决定
            data['next'] = items[0]['next']
            if 'message' in items[0]:
                data['message'] = items[0]['message']
        if pid and not rows and not tp:
            data.update(why_not_listed(pid, claims, lean, '--all' in argv))
        return out(data)
    if pid and not rows and not tp:   # 人读模式也说明搜不到的原因
        why = why_not_listed(pid, claims, lean, '--all' in argv)
        print(why['message'] + (f'\n下一步：{why["next"]}' if why['next'] else ''))
        return
    print(f'可领取 / 可接力 {len(rows)} 篇（标「线索」的有历史线索、「接力」的有未覆盖结论或 open 命题可接力）：')
    for t in rows[:limit]:
        c = claims.get(t['id'])
        tag = '接力' if owner(lean, t['id']) else '跳过' if t.get('skip_reports') else '线索' if (c or {}).get('leads') else '复核' if c else '    '
        b = f'赏金×{bounty(t):g}' if bounty(t) > 1 else ''
        print(f"{t['id']:15} {tag} {b:6} 引用{t.get('citations') or 0:<5} {(t.get('field') or '')[:16]:16} {(t.get('title') or '')[:70]}")


def todo(argv, user=None):
    """不领新论文时能做的事（审核、第二版、等价由审计台 AI 做）：
    ① 还没人形式化的历史线索；② 待接力的冻结 open 命题（可直接 prove / refute）；③ 还没覆盖的四类主结论。"""
    limit = flag(argv, '--limit', 20, int)
    sev = flag(argv, '--severity', '')
    user = (me() if user is None else user).lower()
    lean = get('lean.json')
    forms = lean.get('forms', {})
    paper_main = {}
    for f in forms.values():
        m_lbl = ((f.get('coverage') or {}).get('main') or '').strip()
        if m_lbl and f.get('paper') and f['paper'] not in paper_main:
            paper_main[f['paper']] = m_lbl
    open_list = []
    for c in open_claims(lean):
        if (c.get('user') or '').lower() == user:
            continue
        m_lbl = paper_main.get(c.get('paper') or '', '')
        # 仅引用主定理的例子也含相同编号，主定理标记仍要求完整标签相同。
        is_main = bool(m_lbl and _norm_label(m_lbl) == _norm_label(c.get('label')))
        open_list.append(dict(claim=c['id'], paper=c['paper'], label=c.get('label'), author=c.get('user'),
                              is_main=is_main, why=str(c.get('open') or '')[:200],
                              next=f'python3 desk.py prove {c["id"]} solution.lean --wait --json',
                              message='先写好 solution.lean，找到反例则把 prove 换成 refute。'))
    open_list.sort(key=lambda x: (not x['is_main'], x['paper'], x['claim']))
    gaps = [dict(paper=pid, missing=miss, owner=owner(lean, pid),
                 next='python3 desk.py prompt tasks --json',
                 message=f'只补 missing 里的结论，写好后运行 python3 desk.py formalise {shlex.quote(pid)} meta.json claims.lean --wait --json。找到错或证出主定理照常计分。')
            for pid in sorted({f.get('paper') for f in forms.values() if f.get('paper')}) if (miss := open_missing(lean, pid))
            and (owner(lean, pid) or '').lower() != user]
    leads = [dict(paper=x['paper'], severity=x.get('severity'), label=x.get('label'),
                  next=f'python3 desk.py claim {shlex.quote(x["paper"])} --wait --json')
             for x in get('lean_queue.json') if (x.get('lean') or {}).get('status') == 'queued' and (not sev or x.get('severity') == sev)
             and not owner(lean, x['paper'])]
    if JSON:
        return out(dict(status='ok', leads=leads[:limit], open_claims=open_list[:limit], gaps=gaps[:limit]))
    print(f'① 历史线索等形式化 {len(leads)} 条（python3 desk.py claim <arXiv 编号> 领取，照常 formalise，务必覆盖这条结论）：')
    for x in leads[:limit]:
        print(f"{x['paper']:12} {x['severity'] or '':4} {str(x['label'] or '')[:70]}")
    print(f'\n② 待接力的冻结 open 命题 {len(open_list)} 条（直接 prove / refute，证出主定理或找到错接力者拿 80% 分）：')
    for x in open_list[:limit]:
        star = '[主定理] ' if x['is_main'] else ''
        print(f"{x['claim']:14} {x['paper']:12} {star}{str(x['label'] or '')[:50]}")
    print(f'\n③ 未覆盖的主结论 {len(gaps)} 篇（立即开放接力，formalise 这篇论文、只写这几条即可）：')
    for x in gaps[:limit]:
        print(f"{x['paper']:12} @{x['owner']} 缺：{'、'.join(x['missing'][:8])}")
    print('\n其余时候：python3 desk.py tasks 领一篇新论文。')


def replaced_submissions(forms):
    """同一作者对同一篇论文的旧提交编号 -> 最新提交编号。盲写复核是另一个流程。"""
    groups = {}
    for fid, f in forms.items():
        author, paper = str(f.get('user') or '').lower(), f.get('paper')
        if author and author != AI and paper and not f.get('second_of'):
            groups.setdefault((author, paper), []).append(fid)
    issue = lambda fid: forms[fid].get('issue') or 0
    replaced = {}
    for ids in groups.values():
        latest = max(ids, key=issue)
        replaced.update((fid, latest) for fid in ids if issue(fid) < issue(latest))
    return replaced



def superseded_forms(forms, claims):
    """所有非 retired 命题均被新版按 label 覆盖的旧形式化编号。部分覆盖的旧版仍有效。"""
    replaced = replaced_claims(forms, claims)
    by_form = {}
    for identifier, claim in claims.items():
        if claim.get('status') != 'retired':
            by_form.setdefault(claim.get('form'), []).append(claim.get('id', identifier))
    return {fid for fid in replaced_submissions(forms)
            if all(cid in replaced for cid in by_form.get(fid, ()))}


def _label_index(labels):
    """把一批标签建成本地索引 (norm 集合, {(kind, num): [sub_set, ...]})，让大批匹配从 O(N²) 降到 O(1)。"""
    norms, by_atom = set(), {}
    for lb in labels:
        k = _norm_label(lb)
        if not k:
            continue
        norms.add(k)
        for kn, part in _label_atoms(k):
            by_atom.setdefault(kn, []).append(part)
    return norms, by_atom


def _label_hits(lb, idx):
    k = _norm_label(lb)
    if not k:
        return False
    norms, by_atom = idx
    if k in norms:
        return True
    for kn, part in _label_atoms(k):
        for q in by_atom.get(kn, ()):
            if _sub_match(part, q):
                return True
    return False


def replaced_claims(forms, claims, user=None):
    """同一作者对同一篇论文交了新版后，被新版按 label 精确覆盖的旧命题编号 -> 最新覆盖它的形式化编号。
    只在较新的同作者同论文形式化（非 second_of）里出现相同 label 时才算被替换：
    - 旧命题未过审（pending / disputed）或已被裁判判为原版读错（differ.outcome == 'original'）：新版出现同 label 的命题或 skipped 即替换；
    - 旧命题已过审（frozen / proved / refuted）且非原版读错：只有新版出现同 label 的已过审命题或 skipped 才替换，
      新版未提及或尚未过审的条目不会作废旧版已过审命题。"""
    u_filter = str(user or '').lower() or None
    groups = {}
    for fid, f in forms.items():
        author, paper = str(f.get('user') or '').lower(), f.get('paper')
        if author and author != AI and paper and not f.get('second_of'):
            if u_filter and author != u_filter:
                continue
            groups.setdefault((author, paper), []).append(fid)
    multi = {fid for fids in groups.values() if len(fids) >= 2 for fid in fids}
    if not multi:
        return {}
    issue = lambda fid: forms[fid].get('issue') or 0
    by_form = {}
    for c in claims.values():
        if c.get('status') == 'retired':
            continue
        fid = c.get('form')
        if fid in multi:
            by_form.setdefault(fid, []).append(c)
    all_idx, app_idx = {}, {}
    for fid in multi:
        skips = [x.get('label') for x in (forms[fid].get('skipped') or []) if isinstance(x, dict) and x.get('label')]
        fcs = by_form.get(fid, ())
        all_lbs = skips + [c['label'] for c in fcs if c.get('label')]
        app_lbs = skips + [c['label'] for c in fcs if c.get('label') and c.get('status') in ('frozen', 'proved', 'refuted')]
        all_idx[fid] = _label_index(all_lbs)
        app_idx[fid] = _label_index(app_lbs)
    replaced = {}
    for fids in groups.values():
        if len(fids) < 2:
            continue
        fids.sort(key=issue)
        for i, old_fid in enumerate(fids[:-1]):
            old_issue = issue(old_fid)
            newer = [nf for nf in fids[i + 1:] if issue(nf) > old_issue]
            if not newer:
                continue
            for c in by_form.get(old_fid, ()):
                lb = c.get('label')
                if not lb:
                    continue
                approved_old = (c.get('status') in ('frozen', 'proved', 'refuted')
                                and (c.get('differ') or {}).get('outcome') != 'original')
                idx_map = app_idx if approved_old else all_idx
                for nf in reversed(newer):
                    if _label_hits(lb, idx_map[nf]):
                        replaced[c['id']] = nf
                        break
    return replaced


def needs_rewrite(c, form, equiv):
    """裁判认为原版读错，作者需要改写，或者申请复核。"""
    return (not equiv and (c.get('differ') or {}).get('outcome') == 'original'
            and (c.get('status') == 'refuted' or (c.get('status') == 'proved' and form.get('package'))))


def mine_rows(lean, leases, user):
    """返回 (todo, waiting, done)。CLI 和网页都从 done 中取出 superseded 行，放进历史版本。"""
    claims, forms = lean.get('claims', {}), lean.get('forms', {})
    u = user.lower()
    todo_items, waiting, done = [], [], []
    for pid, c in sorted(leases.items()):
        if c.get('status') == 'claimed' and c.get('user', '').lower() == u and not owner(lean, pid):
            todo_items.append(dict(paper=pid, status='claimed', since=c.get('at'),
                                   next=f'python3 desk.py prompt {shlex.quote(pid)} --json',
                                   message=f'写好后运行 python3 desk.py formalise {shlex.quote(pid)} meta.json claims.lean --wait --json'))
    replaced = replaced_claims(forms, claims, user=u)
    forms_by_paper, claims_by_paper = {}, {}
    for fid, f in forms.items():
        pid = f.get('paper')
        if pid:
            forms_by_paper.setdefault(pid, {})[fid] = f
    for cid, c in claims.items():
        pid = c.get('paper')
        if pid:
            claims_by_paper.setdefault(pid, {})[cid] = c
    owned_papers = []
    seen_papers = set()
    for f in sorted(forms.values(), key=lambda f: f.get('issue') or 0):
        pid = f.get('paper')
        if not pid or pid in seen_papers or str(f.get('user', '')).lower() != u or f.get('second_of'):
            continue
        sub = dict(forms=forms_by_paper.get(pid, {}), claims=claims_by_paper.get(pid, {}))
        if (owner(sub, pid) or '').lower() != u or f.get('all_skipped'):
            continue
        seen_papers.add(pid)
        owned_papers.append(pid)
    for pid in owned_papers:
        sub = dict(forms=forms_by_paper.get(pid, {}), claims=claims_by_paper.get(pid, {}))
        cov = user_cover(sub, pid, user)
        if not cov or not cov[2]:
            continue
        best_f, frac, _ = cov
        still = open_missing(sub, pid)
        if not still:
            continue
        todo_items.append(dict(paper=pid, form=best_f.get('id'), status='incomplete', coverage=round(frac, 3), missing=still,
                               next=f'python3 desk.py prompt {shlex.quote(pid)} --json',
                               message=f'只需补交未覆盖的 {"、".join(still[:10])} 后重新 formalise，写不出的在 skipped 写明原因；'
                                       '旧版已过审的命题保留生效，无需重复提交。未覆盖结论也已向所有人开放接力。'))

    def archive(row, replacement):
        row.update(previous_status=row['status'], status='superseded', replacement=replacement, matched=True,
                   message=f'已在 {replacement} 中按标签更新或跳过，旧版归档。')
        done.append(row)

    for c in sorted(claims.values(), key=lambda c: c['id']):
        if c.get('user', '').lower() != u:
            continue
        st = c.get('status')
        form = forms.get(c.get('form')) or {}
        replacement = replaced.get(c['id'])
        row = dict(claim=c['id'], paper=c['paper'], label=c.get('label'), status=st)
        if st == 'disputed':
            ai = [r for r in c.get('reviews', []) if r.get('verdict') == 'problem']
            row['why'] = (ai[-1].get('note') if ai else '') or ''
            if (c.get('appeal') or {}).get('status') == 'open':
                row.update(status='appealing', issue=c['appeal'].get('issue'), next='python3 desk.py mine --json')
                waiting.append(row)
                continue
            if replacement:
                archive(row, replacement)
                continue
            row['next'] = f'python3 desk.py prompt {shlex.quote(c["paper"])} --json'
            row['message'] = ('照 why 改好后只需重交这条并运行 formalise（旧版已过审命题保留生效，无需重复提交）。' +
                              ('' if c.get('appeal') else f'确信判错了可运行 python3 desk.py appeal {c["id"]} --wait --json'))
            todo_items.append(row)
        elif replacement and st in ('pending', 'frozen'):
            if c.get('open'):
                row['why'] = str(c['open'])[:500]
            archive(row, replacement)
        elif st == 'frozen' and (c.get('open') or c.get('stuck')):
            row.update(status='stuck', why=str(c.get('open') or '')[:500],
                       message=f'已记为 open，其他人或审计台 AI 可接力。以后仍可运行 python3 desk.py prove {c["id"]} proof.lean --wait --json，反例用 refute。')
            waiting.append(row)
        elif st == 'frozen':
            row['next'] = f'python3 desk.py solve {c["form"]} proofs.lean --wait --json'
            row['message'] = (f'先写好 proofs.lean，也可以单条 prove 或 refute {c["id"]}。试过证不出也找不到反例时运行 '
                              f'python3 desk.py stuck {c["id"]} "<卡在哪、缺哪条定理>" --wait --json，之后不再列进待办')
            todo_items.append(row)
        elif st == 'pending':
            dfr = (form.get('ai_review') or {}).get('deferred') or {}
            row['message'] = ('附了反例，等另一家模型独立双审（' + str(dfr.get('why') or '')[:120] + '）' if c['id'] in (dfr.get('claims') or []) else
                              '第二版交齐后就能核对原文，两版审核通过且 Lean 证出等价才冻结' if form.get('review_first') else
                              '有人在复核（照原文独立写一版）' if c['id'].split('.')[0] + 's' + c['id'].split('_')[-1] in forms else
                              '交一份审一份上线前交的，由审计台 AI 直接审核写法（一次性清仓）' if (form.get('at') or '~') < PEER_CUTOFF else
                              '等另一位参与者复核：照原文独立写一版、证出两版一致就冻结；24 小时没人接由审计台 AI 审核')
            waiting.append(row)
        elif st == 'refuted' or (st == 'proved' and form.get('package')):
            j = c.get('judge') or {}
            # 作废的等价谁来重证：清仓批次由审计台 AI 重证，之后交的等参与者重交 equiv（同 lean_desk.revoke_equiv）
            redo_equiv = ('等审计台 AI 重新证明两版等价' if (form.get('at') or '~') < PEER_CUTOFF
                          else '等第二版的作者或其他人重新交 equiv（不能是空洞的）')
            conf = bool(view(c).get('equiv'))   # 有别人独立写的版本和它证出了等价
            reports = [r for r in c.get('reports', []) if r.get('status') == 'open']
            d = c.get('differ') or {}
            if st == 'proved' and conf:
                done.append(row)
            elif needs_rewrite(c, form, conf):
                why = '；'.join(str(x.get('difference') or x.get('why') or '')[:300] for x in d.get('verdicts') or [])
                row.update(status='misformal_suspected', why=why[:500])
                if replacement:
                    archive(row, replacement)
                    continue
                row.update(next=f'python3 desk.py prompt {shlex.quote(c["paper"])} --json',
                           message=('两家模型都认为这条形式化和原文不符。照 why 改好后只需重交这条并运行 formalise；觉得判错了运行 '
                                    f'python3 desk.py misformal {c["id"]} "<为什么形式化没错>" --wait --json'))
                todo_items.append(row)
            elif not conf and replacement:
                archive(row, replacement)
            elif st == 'proved':
                # Lean 证明通过后，审计包还要有独立等价才能计分（lean_desk.proof_counts）。
                row['why'] = ('之前的两版等价证明没通过现在的检查，已作废，' + redo_equiv if c.get('vacuous_equiv') and not d else
                              '两版差异还没有定论，等人核对' if d else
                              '还没有有效的独立第二版等价证明，暂未计分')
                row['next'] = 'python3 desk.py mine --json'
                waiting.append(row)
            elif not conf and c.get('vacuous_equiv') and not d:
                vwhy = str(c['vacuous_equiv'][-1].get('why') or '')
                row['message'] = (('之前的两版等价证明没能按现在的规则查完' if vwhy.startswith('补查') else '之前的两版等价证明是空洞的')
                                  + '（' + vwhy[:120] + '），已作废，暂时不是 Lean 确认、不计分；' + redo_equiv)
                waiting.append(row)
            elif not conf:
                sec = (forms.get(c['id'].split('.')[0] + 's' + c['id'].split('_')[-1]) or {})
                redos = int(c.get('second_redos') or (1 if c.get('second_redone') else 0))
                vs = d.get('verdicts') or []
                rescue = (len(vs) >= 2 and all(x.get('equivalent') for x in vs) and not c.get('equiv_rescued')
                          and (form.get('at') or '~') < PEER_CUTOFF)   # 同 lean_desk.unclear_next：都说等价的先补证一次
                row['message'] = ((f'两版证不出等价，第二版重写过 {redos} 次还是证不出，等人来看' if redos >= SECOND_REDOS and not rescue else
                                   '两版证不出等价，模型也没判出是哪一版读错了，会接着补证等价或重写第二版') if d else
                                  '等另一位参与者的第二版和它证出等价' if sec else
                                  '等其他参与者照原文盲写第二版，之后证明等价')
                waiting.append(row)
            elif reports and all(r.get('auto') for r in reports):
                row.update(status='confirmed', message='公示前审计台 AI 对照原文复核写法（两家模型），通过后走自动关卡')
                waiting.append(row)
            elif reports:
                row.update(status='confirmed', message='有人提了异议，已撤下公示，等审计台 AI 复核')
                waiting.append(row)
            elif view(c).get('public'):
                row.update(status='published', severity=c.get('severity'))
                done.append(row)
            elif j:
                row.update(status='confirmed', severity=c.get('severity'),
                           message=('已在 ' + j['version']['corrected_in'] + ' 改正，不进展示厅') if (j.get('version') or {}).get('corrected_in')
                           else '自动关卡没通过（重算没确认反例或版本核对没过），不进展示厅')
                done.append(row)
            else:
                row.update(status='confirmed', message='等自动关卡（定性、核对版本、重算）')
                waiting.append(row)
        else:
            done.append(row)
    for r in todo_items + waiting + done:
        r['meaning'] = CLAIM_STATUS.get(r['status'], '')
    models = lean.get('models') or {}
    for row in todo_items + waiting + done:   # 物理/工程论文：结论只到数学推导，物理模型未核（AUDIT_STANDARD 第 1 节）
        if models.get(row.get('paper')):
            row['model'] = '数学推导已确认，物理模型未核。Lean 不核对的建模假设：' + models[row['paper']]
    return todo_items, waiting, done


def soft_get(name, default):
    """读得到就读，读不到（新加的数据文件、网络问题）用默认值，不退出。"""
    try:
        return get(name)
    except (Exception, SystemExit):  # noqa: BLE001
        return default


MAX_WORKERS = 50


def turn_key(user, slot=1):
    """第一个位置沿用单人版的记录，GitHub 用户名不含冒号。"""
    return user.lower() if slot == 1 else f'{user.lower()}:{slot}'


def review_batch(turns, user, cid):
    """找这一篇所在的批次。别篇没交齐盲写不应拖住这一篇。"""
    for slot in range(1, MAX_WORKERS + 1):
        batch = turns.get(turn_key(user, slot), [])
        if cid in batch:
            return batch
    return []


def review_tasks(lean, duties, user, batch):
    """给 Agent 的下一步。盲写时只给原文位置，不给原版 Lean 或作者的转述。"""
    rows = []
    for cid in batch:
        c = lean['claims'].get(cid)
        if not c:
            continue
        f = lean['forms'][c['form']]
        version = f.get('version') or ''
        sid = c['form'] + 's' + cid.split('_')[-1]
        sec = lean['forms'].get(sid) or {}
        b = sid + '.claim_1'
        d = duties.get(cid) or {}
        if (d.get('user', '').lower() == user.lower() and plus_days(d['at'], 1) > now()
                and c['status'] in ('pending', 'proved', 'refuted') and sec.get('user') in (None, 'desk-ai')):
            rows.append(dict(kind='second', claim=cid, paper=c['paper'], label=c['label'], version=version,
                             source=paper_url(c['paper']) + (version if version.startswith('v') else ''),
                             assumptions=(lean.get('models') or {}).get(c['paper'], ''), until=plus_days(d['at'], 1), until_beijing=beijing_time(plus_days(d['at'], 1)),
                             next=f'python3 desk.py second {cid} second.lean --wait --json'))
        elif (sec.get('user', '').lower() == user.lower() and sec.get('second_of') == cid
              and c['status'] in ('pending', 'proved', 'refuted') and not c.get('differ')
              and not any(e.get('other') == b for e in c.get('equiv', []))):
            rows.append(dict(kind='equiv', claim=cid, other=b, paper=c['paper'], second_issue=sec.get('issue'),
                             next=f'python3 desk.py equiv {cid} {b} equiv.lean --wait --json'))
    return [r for r in rows if r['kind'] == 'second'] or rows


def duty_rows(lean, duties, user, *, replaced=None):
    """派给 user 的复核（还没交的）和交了第二版、还没证出等价的。过期的复核不列（机器人每小时收回）。"""
    u, claims, forms, rows = user.lower(), lean.get('claims', {}), lean.get('forms', {}), []
    if replaced is None:
        replaced = replaced_claims(forms, claims)

    for cid, d in sorted(duties.items()):
        orig = claims.get(cid)
        if not orig or orig.get('status') not in ('pending', 'proved', 'refuted'):
            continue
        if orig['status'] == 'pending' and cid in replaced:   # 旧版待审被新版按标签替换后租约失效；已经派出去的证明、证伪照旧有效
            continue
        sid = cid.split('.')[0] + 's' + cid.split('_')[-1]
        # 已有第二版要看是谁写的：审计台 AI 以前写的、判不出的旧第二版（lean_desk.replaceable_second）照样派人重写，
        # 不能因为它在就把复核藏起来（2026-12-15 线上：派了 3 条，mine 一条都看不到）
        done = sid in forms and str(forms[sid].get('user', '')).lower() != 'desk-ai'
        if str(d.get('user', '')).lower() != u or done or plus_days(d.get('at') or now(), 1) <= now():
            continue
        rows.append(dict(claim=cid, paper=d.get('paper'), status='duty', since=d.get('at'), until=plus_days(d['at'], 1), until_beijing=beijing_time(plus_days(d['at'], 1)),
                         next=f'python3 desk.py second {cid} second.lean --wait --json',
                         message=f'复核：只照论文原文把 {orig.get("label") or cid} 写成 def claim_1 : Prop，不看原版 Lean'))
    for f in sorted(forms.values(), key=lambda f: f.get('issue') or 0):
        orig = claims.get(f.get('second_of') or '')
        b = claims.get(f'{f.get("id")}.claim_1')
        if (not orig or not b or str(f.get('user', '')).lower() != u
                or orig.get('status') not in ('pending', 'proved', 'refuted') or orig.get('differ')):
            continue
        if orig['id'] in replaced:
            continue
        if any(e.get('other') == orig['id'] for e in b.get('equiv') or []):
            continue
        if orig['status'] != 'pending' and view(orig).get('equiv'):
            continue   # 原版已经和别人的版本证出等价了，这份第二版不用再证
        rows.append(dict(claim=b['id'], paper=f.get('paper'), status='peer_equiv', of=orig['id'],
                         next=f'python3 desk.py equiv {orig["id"]} {b["id"]} equiv.lean --wait --json',
                         message='证明你的第二版和原版等价，证出来拿复核分'))
    return rows


DOI_WAIT = ('waiting_pdf', 'waiting_metadata')


def arxiv_switch(pid):
    return dict(pdf_result='arxiv', pdf_used=False, message=f'已改用 arXiv {pid}，未采用补交链接。')


def doi_receipt(p):
    """原推荐 issue 里的登记回执不会随定时补取更新。以同一 issue 的最新记录为准。"""
    state, pid = p['status'], p['id']
    r = dict(paper=pid, issue=p['issue'], screen=state, status='ok',
             next=f'python3 desk.py status {p["issue"]} --json')
    if state in DOI_WAIT:
        if arxiv_id(pid):
            r['message'] = 'arXiv 题录暂时未取到。已登记，系统会合批补取，不用重复推荐。'
            if p.get('metadata_retry_at'):
                r['retry_at'] = p['metadata_retry_at']
            return r
        r['message'] = 'DOI 已登记，系统会自动补取题录和全文，暂不可领取。无需重复推荐。'
        if state == 'waiting_pdf' and 'pdf_failures' in p:
            r['pdf_failures'] = p['pdf_failures']
            reasons = {0: '连接失败或地址受限', 413: '文件过大', 422: '未取得完整 PDF'}
            detail = '、'.join(reasons.get(code, f'HTTP {code}') for code in p['pdf_failures'])
            r['message'] += '最近一次下载结果为' + detail + '。' if detail else '目录未提供可用的公开 PDF 地址。'
    elif state == 'pending':
        downloaded = pid.startswith('doi:') and p.get('pdf') and p.get('pdf_sha256')
        r.update(status='pending', message=('已经补齐原文，' if downloaded else '') + '等待审计台 AI 判断。')
    elif state == 'accepted':
        r.update(screen='ok', claim=p.get('claim', ''), why=p.get('why', ''),
                 message='已通过筛选，查看当前任务。', next=f'python3 desk.py tasks --search {shlex.quote(pid)} --json')
    else:
        r.update(status='rejected', screen='rejected', why=p.get('why', ''), reason=p.get('reason', state),
                 message=p.get('why') or '未通过筛选。', next='python3 desk.py mine --json')
    if p.get('requested_doi') and not pid.startswith('doi:'):
        message = r['message']
        r.update(arxiv_switch(pid))
        r['message'] += message
    return r


def recommended_rows(proposals, credits, user):
    """我推荐过的论文：现在到哪一步、得了多少推荐分。只供查看，不进 todo（推荐人没有必须做的事）。"""
    u, got, rows = user.lower(), {}, []
    for c in credits:
        if c.get('kind') == 'recommend' and str(c.get('user', '')).lower() == u:
            got[c.get('paper')] = c.get('points', 0)
    for p in proposals:
        if str(p.get('user', '')).lower() != u:
            continue
        pid, st = p['id'], p.get('status')
        r = dict(paper=pid, title=p.get('title', ''), status=st, points=got.pop(pid, 0) if st == 'accepted' else 0, issue=p.get('issue'))
        r.update({k: p[k] for k in ('claim', 'why', 'reason') if p.get(k)})
        r['next'] = (f'python3 desk.py tasks --search {shlex.quote(pid)} --json' if st == 'accepted' else
                     f'python3 desk.py status {p["issue"]} --wait --json' if st == 'pending' and p.get('issue') else '')
        if st in DOI_WAIT and p.get('issue'):
            receipt = doi_receipt(p)
            r.update(next=receipt['next'], message=receipt['message'])
            if 'pdf_failures' in receipt:
                r['pdf_failures'] = receipt['pdf_failures']
        elif p.get('requested_doi') and not pid.startswith('doi:'):
            r.update(arxiv_switch(pid))
        rows.append(r)
    # 更早的推荐没有待审区记录，有分的也列出来
    return rows + [dict(paper=pid, status='accepted', points=pts, next=f'python3 desk.py tasks --search {shlex.quote(pid)} --json')
                   for pid, pts in got.items()]


def mine(user, read_only=False):
    """我的领取、形式化和命题：现在什么状态、下一步做什么。--json 给 Agent。"""
    u = user.lower()
    lean = get('lean.json')
    todo_items, waiting, done = mine_rows(lean, get('claims.json'), user)
    todo_items = duty_rows(lean, soft_get('duties.json', {}), user) + todo_items   # 派的复核排最前（交一份审一份）
    # 和 ci.board 一致：AI4math 导入的早期贡献单列，不计入榜单总分。
    points = early_points = 0
    credits = get('lean_credits.json')
    for credit in credits:
        if str(credit.get('user', '')).lower() != u:
            continue
        if credit.get('source') == 'AI4math':
            early_points += credit.get('points', 0)
        else:
            points = round(points + credit.get('points', 0), 2)
    auth_errs = latest_ai_auth_errors()
    history = [r for r in done if r['status'] == 'superseded']
    done = [r for r in done if r['status'] != 'superseded']
    data = dict(status='ok', user=user, points=points, early_points=early_points, todo=todo_items, waiting=waiting, done=done, history=history,
                next=todo_items[0]['next'] if todo_items else 'python3 desk.py tasks --json',
                message=todo_items[0].get('message', '') if todo_items else '没有要你处理的，可以查看新任务。')
    recommended = recommended_rows(soft_get('proposals.json', []), credits, user)
    if recommended:
        data['recommended'] = recommended
    if auth_errs:
        data['ai_auth_errors'] = auth_errs
    if has_scope('notifications') is False:   # 查不出来（GH_TOKEN 等）不提示，免得来回绕
        data['warning'] = MUTE_HINT
    if not read_only:
        tidy()
    if JSON:
        return out(data)
    print(f'@{user}：{points} 分')
    if early_points:
        print(f'早期贡献 {early_points} 分（AI4math 荣誉记录，不计入总分）')
    if auth_errs:
        print('\n⚠ 审计台 AI 模型渠道不可用（密钥失效或额度用完，请维护者检查对应 GitHub Secret 或充值）：')
        for e in auth_errs:
            print(f"  {e['provider']}: {e['error']}（{e['lane']} {beijing_time(e['at'])} 北京时间）")
    for title, rows in (('要你处理', todo_items), ('等结果', waiting), ('已结束', done), ('历史版本', history)):
        print(f'\n{title} {len(rows)} 项：')
        for r in rows:
            if r.get('until_beijing'):
                print(f"  请在 {r['until_beijing']} 前提交（北京时间）")
            print(f"  {r.get('claim') or r.get('paper'):16} {r['status']:10} {r.get('next', '')}" +
                  (f"\n      {r['message']}" if r.get('message') else '') +
                  (f"\n      含义：{r['meaning']}" if r.get('meaning') else '') + (f"\n      why：{r['why'][:200]}" if r.get('why') else ''))
    if recommended:
        print(f'\n推荐过 {len(recommended)} 篇，得推荐分 {sum(r["points"] for r in recommended)}：')
        for r in recommended:
            print(f"  {r['paper']:16} {r['status']:10} {r['points']} 分  {r.get('message') or r.get('claim') or r.get('why') or ''}"[:200])
    print('\n下一步：' + data['next'])


def latest_ai_auth_errors():
    """读取 data/ai_usage.json 各车道最近一轮的渠道不可用报错（401/403 密钥失效、402/花费上限额度用完）；恢复后新一轮无报错即自动消失。"""
    try:
        rows = get('ai_usage.json') or []
    except Exception:  # noqa: BLE001
        return []
    latest_by_lane = {}
    for r in rows:
        if isinstance(r, dict) and r.get('at'):
            lane = r.get('lane') or 'all'
            if lane not in latest_by_lane or str(r['at']) >= str(latest_by_lane[lane]['at']):
                latest_by_lane[lane] = r
    out_errs, seen = [], set()
    for lane, r in sorted(latest_by_lane.items()):
        for provider, err in sorted((r.get('auth_errors') or {}).items()):
            if provider not in seen:
                seen.add(provider)
                out_errs.append(dict(provider=provider, error=str(err), lane=lane, at=r.get('at', '')))
    return out_errs


CLAIM = re.compile(r'^A\d+(?:s\d+)?\.claim_\d+$')
FORM_ID = re.compile(r'^A\d+$')
FORM = re.compile(r'^A\d+$')
BOT = 'github-actions[bot]'
RESULT = re.compile(r'<!-- desk-result (\{.*?\}) -->', re.S)
BODY_SEP = '\n\n---\n\n**审计台机器人**：'   # 和 .github/actions/commit-and-reply 追加到正文的分隔一致
EXIT = {'ok': 0, 'review_required': 3, 'fail': 1, 'rejected': 1, 'fault': 2, 'pending': 3, 'unknown': 4}
PEER_CUTOFF = '2026-12-15T06:49:57Z'   # 同 lean_desk.PEER_CUTOFF：之前交的形式化一次性清仓，由审计台 AI 处理
SECOND_REDOS = 1   # 同 lean_desk.SECOND_REDOS：两版证不出等价时第二版最多重写几次，用完才停住等人看

# 状态码的白话：mine、status 的输出里放在 meaning。前 8 个和 tools/ci.py 的 STATUS_ZH 一致（机器人回复用那份）。
CLAIM_STATUS = {
    'pending': '等复核。新提交要有独立第二版、Lean 等价和审计台 AI 对两版的原文核对，旧提交按原流程处理',
    'disputed': '审核没通过（原因见 why），照 why 改好后重交',
    'frozen': '审核通过，Lean 写法定下来了；还没人证明它成立，也没人推翻它',
    'proved': '已证明成立：有 Lean 证明，按这份 Lean 写法这条结论成立',
    'refuted': '已被推翻：有 Lean 反例，按这份 Lean 写法这条结论不成立；'
               '还要有独立的第二版证明两版等价，并通过自动关卡（定性、核对版本、重算），才算 Lean 确认的问题',
    'retired': '已作废，不再算数',
    'second': '别人照原文盲写的第二版，只用来和原版对照',
    'duty': '派给你的复核：不看原版 Lean，只照论文原文把这条写成 def claim_1 : Prop，用 second 交',
    'peer_equiv': '你交的第二版还没和原版证出等价：证出来就拿复核分；48 小时没人证出，审计台 AI 会判是哪一版读错了',
    # 下面这些只出现在 mine 里
    'claimed': '论文领到了，等你交形式化',
    'incomplete': '形式化还缺几条结论没写',
    'superseded': '这条来自历史提交，当前待办按新版和仍在进行的复核计算',
    'appealing': '复审申请已受理，等审计台 AI 回复',
    'stuck': '你记过证不出，等其他人接力',
    'misformal_suspected': '两家模型都认为原来的 Lean 写法和原文不符，照 why 改好后重新 formalise；只是照抄原文笔误被判错的，用 misformal 请 AI 再复核',
    'confirmed': 'Lean 证伪，独立的第二版也证明了等价；还要通过自动关卡（定性、核对版本、重算）才算 Lean 确认的问题',
    'published': 'Lean 确认的问题：通过了自动关卡，已公示在问题页',
}


class Usage(SystemExit):
    """用法错。--json 时 cli 会把 next 指到这条命令自己的帮助。"""


def need(ok, usage):
    if not ok:
        raise Usage('用法：python3 desk.py ' + usage)


def command_help(cmd):
    """从总帮助里截出一条命令的用法：它的每种写法和缩进说明。提交命令另附报模型的说明。没有这条命令返回 ''。"""
    keep, on, model, on_model = [], False, [], False
    for line in __doc__.splitlines():
        m = re.match(r'  python3 tools/desk\.py (\S+)', line)
        if m:
            on, on_model = m.group(1) == cmd, False
        elif not line.startswith('      ') and not line.startswith('  方向：'):   # 回到两格缩进的是通用说明
            on, on_model = False, line.startswith('  提交命令（')
        if on:
            keep.append(line)
        elif on_model:
            model.append(line)
    if keep and cmd in ('claim', 'formalise', 'solve', 'second', 'equiv', 'prove', 'refute', 'misformal'):
        keep += model
    return '\n'.join(keep)


def show_help(cmd=None):
    """总帮助，或一条命令的帮助（给 Agent 省上下文）。"""
    text = command_help(cmd) if cmd else ''
    if not text:
        return out(dict(status='ok', help=__doc__, commands=list(COMMANDS)), __doc__)
    return out(dict(status='ok', command=cmd, help=text), text)


def flag(a, name, default, cast=str):
    """取 --name 后面的值；没写值、类型不对都按用法错报，不抛 traceback。"""
    if name not in a:
        return default
    i = a.index(name) + 1
    need(i < len(a) and not a[i].startswith('--'), f'{name} 后面要跟一个值')
    try:
        return cast(a[i])
    except ValueError:
        need(False, f'{name} 后面要跟一个数字，收到的是「{a[i]}」')


def read_file(path):
    """读参与者给的文件；读不到就说清是哪个文件、怎么改。"""
    try:
        return Path(path).read_text(encoding='utf-8')
    except (OSError, UnicodeDecodeError) as e:
        sys.exit(f'读不了文件 {path}（{getattr(e, "strerror", None) or "不是 UTF-8 文本"}）：检查路径，文件要存成 UTF-8')


def read_meta(text, path):
    try:
        meta = json.loads(text)
    except ValueError as e:
        sys.exit(f'{path} 不是合法的 JSON（{e}）：改好后先跑 python3 desk.py lean-check formalise <meta.json> <claims.lean> --json')
    need(isinstance(meta, dict), f'formalise：{path} 最外层要是一个对象 {{"claims": […], "skipped": […]}}')
    claims = meta.get('claims') or []
    need(isinstance(claims, list) and all(isinstance(c, dict) for c in claims),
         f'formalise：{path} 里的 claims 要是对象列表，例如 [{{"name": "claim_1", "label": "Theorem 1", …}}]')
    return meta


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
    # 评论链接末尾的 #issuecomment-123 是评论号；#42、owner/repo#42 则是 issue 简写。
    value = ref.strip()
    if '://' in value or '/issues/' in value:
        value = re.split(r'[?#]', value, maxsplit=1)[0]
    m = re.search(r'(\d+)\s*$', value.rstrip('/'))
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


def paginated_comments(text):
    """gh api --paginate 会连续输出多个 JSON 数组。按页解码，保留评论正文里的 ][。"""
    decoder = json.JSONDecoder()
    pos = 0
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        page, pos = decoder.raw_decode(text, pos)
        yield from page


def result(n, kind=None):
    """机器人对 issue n 的结论：出错、被拒在机器人评论里，成功的在 issue 正文末尾；都没有就是 pending。
    kind：只要这一类的结论（例如审计台 AI 之后补的 ai-review），没有就是 pending。"""
    out = subprocess.run(['gh', 'api', '--paginate', f'repos/{REPO}/issues/{n}/comments'], capture_output=True, text=True)
    if out.returncode:
        sys.exit(out.stderr.strip() or 'gh 失败：先运行 python3 desk.py login')
    found = last = None
    for c in paginated_comments(out.stdout):
        if (c.get('user') or {}).get('login') != BOT:   # 只信机器人，别人在评论里写的不算
            continue
        last = c
        m = RESULT.search(c.get('body') or '')
        k = json.loads(m.group(1)).get('kind', '') if m else ''
        if m and (k == kind if kind else not str(k).startswith('ai-')):   # 审计台 AI 之后补的结论只按 kind 取
            found = dict(json.loads(m.group(1)), issue=n, url=c.get('html_url'),
                         text=RESULT.sub('', c['body']).strip())
    if found:
        return found
    if kind:
        return dict(status='pending', issue=n)
    quiet = body_result(n)
    if quiet:
        return quiet
    if last:   # 旧 issue 或别的流程的回复，没有 JSON：原样给出，让人或 Agent 自己读
        return dict(status='unknown', issue=n, url=last.get('html_url'), text=(last.get('body') or '').strip())
    return dict(status='pending', issue=n)


def print_status(r):
    """旧 issue 的 next 可能是整段说明。保留原文，不从说明里截取命令执行。"""
    hint = r.get('next')
    if not hint and r['status'] == 'pending':
        r['next'] = f'python3 desk.py status {r["issue"]} --wait --json'
    elif hint and not re.fullmatch(r"python3 desk\.py(?: (?:[a-zA-Z0-9_./:@%+=,-]+|'[^'\\]*'))+ --json", hint):   # 单引号里是 DOI（可能带括号）
        r['message'] = hint + (f' {r["message"]}' if r.get('message') else '')
        if r.get('kind') == 'claim' and r['status'] == 'ok' and (pid := paper_ref(r.get('paper') or '')):
            r['next'] = f'python3 desk.py prompt {shlex.quote(pid)} --json'
        else:
            r['next'] = 'python3 desk.py mine --json'
    print(json.dumps(r, ensure_ascii=False))


def poll_result(n, wait, end, kind=None, interval=30):
    """各阶段共用一个截止时间；即使超时也先读一次已有的回复。"""
    r = result(n, kind)
    while wait and r['status'] == 'pending':
        remaining = end - time.monotonic()
        if remaining <= 0:
            break
        time.sleep(min(interval, remaining))
        r = result(n, kind)
    return r


def status(ref, wait=False, timeout=3600, then=None):
    """then：结论是 ok 之后，再等审计台 AI 补的那一类结论（appeal 等 ai-appeal），合在一起打印。
    formalise 不再等：冻结要等另一位参与者复核（交一份审一份），可能要几个小时，用 mine 看。"""
    n = issue_number(ref)
    end = time.monotonic() + timeout
    r = poll_result(n, wait, end)
    if r['status'] == 'pending':
        r['next'] = f'python3 desk.py status {n} --wait --json'
    if r.get('kind') == 'add' and r.get('original_issue'):
        n = r['issue'] = r['original_issue']
        # 旧补交回执把转为 arXiv 的 pending 误写成已下载，不能再输出这段正文。
        if not r.get('pdf_result') and arxiv_id(r.get('paper') or ''):
            r.pop('text', None)
            r.update(arxiv_switch(r['paper']))
    if r.get('kind') == 'add' and r.get('screen') in DOI_WAIT:
        p = next((p for p in soft_get('proposals.json', []) if p.get('issue') == n
                  and (p.get('requested_doi') or p.get('id') == r.get('paper'))), None)
        if p:
            r.pop('text', None)
            r.update(doi_receipt(p))
            if p['status'] == 'pending':
                return add_status(r, wait, end)
    if r.get('kind') == 'add' and r['status'] == 'ok' and r.get('screen') == 'pending':
        return add_status(r, wait, end)
    # 直接运行 status --wait 也要接着等，与提交时加 --wait 的行为一致。
    then = then or {'appeal': 'ai-appeal'}.get(r.get('kind'))
    if then and wait and r['status'] == 'ok' and r.get('claims'):
        a = poll_result(n, wait, end, then)
        if a['status'] == 'pending':
            r.update(status='pending', review='pending', message='审计台 AI 还没回复，过一会儿再查。',
                     next=f'python3 desk.py status {n} --wait --json')
        else:
            r.update(status=a['status'], review=a.get('claims'), why=a.get('why') or {}, next=a.get('next') or '')
            if a.get('message'):
                r['message'] = a['message']
            for key in ('coverage', 'missing', 'incomplete', 'errors'):
                if key in a:
                    r[key] = a[key]
    states = r.get('review') if isinstance(r.get('review'), dict) else r.get('claims') if isinstance(r.get('claims'), dict) else {}
    if states:   # {命题: 状态码} 旁边给白话，不用去查 refuted 是什么意思
        r['meaning'] = {k: CLAIM_STATUS.get(v, '') for k, v in states.items()}
    if r['status'] != 'pending':
        tidy()   # 结果读到了：把机器人处理完的 issue 用自己的账号关掉（机器人不关，免得发邮件）
    print_status(r)
    return EXIT.get(r['status'], 1)


def add_status(r, wait, end):
    """推荐：机器人收下后（screen=pending）再等审计台 AI 的判断（ai-add），合在一起打印。"""
    a = poll_result(r['issue'], wait, end, 'ai-add', interval=60)
    if a['status'] == 'pending':
        r.update(status='pending', message='审计台 AI 还没判断，过一会儿再查。',
                 next=f'python3 desk.py status {r["issue"]} --wait --json')
    else:
        r.update(status=a['status'], screen=a['status'], claim=a.get('claim', ''), why=a.get('why', ''), next=a.get('next', ''))
    if r.get('pdf_result') == 'arxiv':
        r.update(arxiv_switch(r['paper']))
        if a['status'] == 'pending':
            r['message'] += '等待审计台 AI 判断。'
        else:
            r['message'] += a.get('message') or a.get('why') or ''
    if r['status'] != 'pending':
        tidy()
    print_status(r)
    return EXIT.get(r['status'], 1)


def arxiv_id(ref):
    """arXiv 编号的各种写法 → 不带版本号的编号：2501.01234、arXiv:2501.01234v2、https://arxiv.org/abs/…、/pdf/….pdf、math/0207208。"""
    x = re.sub(r'^(?:https?://)?(?:www\.)?arxiv\.org/(?:abs|pdf)/', '', ref.strip(), flags=re.I)
    x = re.split(r'[?#]', x, maxsplit=1)[0]
    x = re.sub(r'^arxiv:\s*', '', x, flags=re.I)
    x = re.sub(r'\.pdf$', '', x, flags=re.I).strip('/')
    # 和 ci.norm_id 同一口径：小写、去版本号、去旧编号里的子类（math.NT/0207208 → math/0207208）。
    x = re.sub(r'v\d+$', '', x.lower())
    x = re.sub(r'^([a-z-]+)\.[a-z]{2}/', r'\1/', x)
    return x if re.fullmatch(r'\d{4}\.\d{4,5}|[a-z-]+/\d{7}', x) else None


def doi_id(ref):
    """DOI 的各种写法 → doi:<小写 DOI>（和 ci.norm_id 同一口径）：10.3390/…、doi:10.3390/…、https://doi.org/10.3390/…。
    arXiv 自己的 DOI（10.48550/arXiv.…）换成 arXiv 编号。不是 DOI 返回 None。"""
    m = re.fullmatch(r"(?:https?://(?:dx\.)?doi\.org/|doi:\s*)?(10\.\d{4,9}/[^\s\"'<>`\\]+)", ref.strip(), re.I)
    if not m:
        return None
    d = m.group(1).lower().rstrip('.,;/')
    while d.endswith(')') and d.count('(') < d.count(')'):
        d = d[:-1].rstrip('.,;')
    a = re.fullmatch(r'10\.48550/arxiv\.(.+)', d)
    return arxiv_id(a.group(1)) if a else 'doi:' + d


TOPIC_ALIAS = {'seq': 'code'}   # 和 tools/ci.py 一致：「序列与密码函数」并进了编码，旧的 --topic seq 照样能用


def topic_id(t):
    return TOPIC_ALIAS.get(t, t)


def paper_ref(ref):
    """论文编号：arXiv 编号或 doi:<DOI>（没有 arXiv 编号的论文，docs/DOI_PAPERS.md）；都看不出返回 None。"""
    return doi_id(ref) or arxiv_id(ref)


def paper_url(pid):
    """原文链接：arXiv 论文链到 abs 页，DOI 论文链到 doi.org。"""
    return 'https://doi.org/' + pid[4:] if pid.startswith('doi:') else f'https://arxiv.org/abs/{pid}'


def add_blocker(pid, read, *, supplement=False):
    """CLI 与 MCP 共用查重。等全文的 DOI 允许原推荐人补地址，最终身份由机器人核对。"""
    check = f'python3 desk.py tasks --search {shlex.quote(pid)} --json'
    if any(t.get('id') == pid for t in read('tasks.json') or []):
        return dict(status='rejected', paper=pid, reason='duplicate', next=check,
                    message=f'{pid} 已在论文池。用 {check} 查看当前可领取或可接力的任务。')
    if any(p.get('id') == pid for p in read('papers.json') or []):
        return dict(status='rejected', paper=pid, reason='audited', next='', message=f'{pid} 已经审计过，换一篇推荐。')
    for p in reversed(read('proposals.json') or []):
        if pid not in (p.get('id'), p.get('requested_doi')):
            continue
        state, issue = p.get('status'), p.get('issue')
        if state not in ('accepted', 'pending', *DOI_WAIT) or (state in DOI_WAIT and supplement):
            continue
        message = ('已经登记，系统会自动补取论文信息和全文。' if state in DOI_WAIT else
                   '已在论文池。' if state == 'accepted' else '已经有人推荐，正在等审计台 AI 判断。')
        return dict(status='rejected', paper=p['id'], reason='duplicate', issue=issue, screen=state,
                    message=message + '不用重复推荐。', next=f'python3 desk.py status {issue} --json' if issue else check)


def add(argv, wait):
    need(argv, 'add <arXiv 编号、DOI 或链接> [为什么值得审] [--pdf 公开HTTPS地址]')
    pid = paper_ref(argv[0])
    need(pid, f'看不出 arXiv 编号或 DOI：{argv[0]}（写成 2501.01234、https://arxiv.org/abs/2501.01234 或 10.3390/photonics13010070）')
    blocked = add_blocker(pid, lambda name: soft_get(name, []) if name == 'proposals.json' else get(name),
                          supplement='--pdf' in argv[1:])
    if blocked:
        out(blocked, blocked['message'])
        sys.exit(EXIT['rejected'])
    args = argv[1:]
    pdf = flag(args, '--pdf', None)
    if pdf is not None:
        need(pid.startswith('doi:') and args.count('--pdf') == 1 and
             re.fullmatch(r'https://[a-zA-Z0-9.-]+(?::443)?(?:/[^\s#\\]*)?', pdf) and len(pdf) <= 2048,
             '--pdf 只用于 DOI。请给一个不含登录信息和片段的公开 HTTPS 地址。')
        pos = args.index('--pdf')
        del args[pos:pos+2]
    body = ('PDF: ' + pdf + '\n' if pdf else '') + ' '.join(args)
    url = gh('--title', f'add {pid}', body=body.strip())
    if wait:
        sys.exit(status(url, wait=True, timeout=7200))
    out(dict(status='pending', paper=pid, url=url, next=f'python3 desk.py status {url} --wait --json',
             message='已提交推荐，等机器人查重和审计台 AI 判断（通常一小时内）。'), url)


AGENT = {}   # main() 从 --model / --harness / --effort 读进来
MODEL_ENV = ('ANTHROPIC_MODEL', 'CLAUDE_MODEL', 'CODEX_MODEL', 'OPENAI_MODEL', 'GEMINI_MODEL', 'STEP_MODEL')
CONFIG_MODEL_SIGNALS = ('codex-config', 'opencode-config')
CODEX_BOARD_EFFORTS = ('minimal', 'low', 'medium', 'high', 'xhigh', 'max', 'persistent')
DATE_SUFFIX = re.compile(r'-(?:19|20)\d{6}$')                       # claude-opus-4-5-20251101
SOFT_SUFFIX = re.compile(r'[-_](?:thinking|think|fast|latest|preview)$')   # 推理模式/别名，不是另一个模型
# claude-4-5-sonnet → claude-sonnet-4.5；claude-opus4-5 → claude-opus-4.5
CLAUDE_VARIANT = (
    (re.compile(r'^claude-(\d+)-(\d+)-(haiku|sonnet|opus|fable|mythos)$'), r'claude-\3-\1.\2'),
    (re.compile(r'^claude-(haiku|sonnet|opus|fable|mythos)(\d+)-(\d+)$'), r'claude-\1-\2.\3'),
)
NEED_MODEL = ('提交要报上做这份活的模型（进网站的模型榜，不影响计分）。你是 AI Agent 的话，你知道自己是哪个模型：'
              '在命令后面加 --model <你的模型 id> 重新运行（JSON 里的 next 就是这条命令，把 <模型 id> 换掉）。知道推理强度时可以加 --effort，例如 --model gpt-6.2-sol --effort xhigh、'
              '--model claude-opus-5-5 --effort high、--model deepseek-v4.1-flash。模型 id 不带推理强度后缀，不写 Harness 名'
              '（codex、cursor 不是模型），名单见 {site}/tools/models.json。也可以设环境变量 DESK_MODEL。'
              '查过系统提示和 Harness 配置仍然确实不知道，才写 --model unknown（这份提交不进模型榜）。')
MODEL_SLOT = '<模型 id>'   # need_model / unknown_model 的 next 里留给 Agent 填的占位，不替它填 unknown


BUILTIN_SIGNALS = (   # 拉不到 tools/harnesses.json 时兜底：常见的几家，顺序同表
    ('amp', [('AMP_CURRENT_THREAD_ID', None, 'high')]),
    ('claude-code', [('CLAUDE_CODE_CHILD_SESSION', None, 'high'), ('CLAUDE_CODE', None, 'medium'),
                     ('CLAUDECODE', None, 'medium')]),
    ('codex', [('CODEX_THREAD_ID', None, 'high'), ('CODEX_SANDBOX', None, 'high')]),
    ('gemini-cli', [('GEMINI_CLI', None, 'high')]),
    ('opencode', [('OPENCODE', None, 'high')]),
    ('cursor', [('CURSOR_AGENT', None, 'high'), ('CURSOR_TRACE_ID', None, 'medium')]),
    ('deepseek-harness', [('DSH_SESSION_ID', None, 'medium')]),
)
SIGNALS = None


def harness_table():
    """Harness 身份表（tools/harnesses.json）：顺序即优先级。仓库里有就用本地的，否则从网站拉；都拿不到用内置的几条。"""
    global SIGNALS
    if SIGNALS is None:
        local = ROOT / 'tools' / 'harnesses.json'
        try:
            SIGNALS = json.loads(local.read_text(encoding='utf-8') if local.is_file() else fetch('tools/harnesses.json'))
        except Exception:  # noqa: BLE001  没网或还没发布：内置的够认出常见的几家
            SIGNALS = dict(harnesses=[dict(id=i, signals=[dict(env=env, value=value, confidence=conf)
                                                         for env, value, conf in sigs])
                                      for i, sigs in BUILTIN_SIGNALS])
    return SIGNALS


def detect_harness(env):
    """按信号表的顺序找第一条命中的：Harness 会嵌套（Amp 也设 CLAUDECODE、Grok Bot 也设 CURSOR_AGENT），
    顺序就是优先级。返回 (Harness, 信号名, 置信度)，认不出返回 ()。只记变量名，不记值。"""
    for h in harness_table().get('harnesses') or []:
        for s in h.get('signals') or []:
            key = s.get('env')
            keys = [key] if isinstance(key, str) else list(key or [])
            if not keys or not all(env.get(k) for k in keys):   # 空串不算命中
                continue
            value = s.get('value')
            if value is not None and env.get(keys[0]) != value:
                continue
            return h['id'], '+'.join(keys), s.get('confidence') or 'medium'
    return ()


def read_codex_turn(lines):
    """找末尾一轮的设置。新一轮刚开始时，上一轮的设置已经过期。"""
    turn = None
    for line in lines:
        if not any(kind in line for kind in (b'"turn_context"', b'"task_started"', b'"turn_started"')):
            continue
        try:
            row = json.loads(line)
        except ValueError:
            turn = {}  # 正在写入新记录时先不猜
            continue
        if not isinstance(row, dict) or not isinstance(payload := row.get('payload'), dict):
            continue
        if row.get('type') == 'turn_context':
            turn = payload
        elif row.get('type') == 'event_msg' and payload.get('type') in ('task_started', 'turn_started'):
            turn = {}
    return turn


def codex_turn(env):
    """按 Codex 提供的会话 ID 读当前一轮，只返回模型和强度。"""
    thread = env.get('CODEX_THREAD_ID', '').lower()
    if not re.fullmatch(r'[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}', thread):
        return ()
    try:
        root = Path(env.get('CODEX_HOME') or Path(env.get('HOME') or env.get('USERPROFILE') or Path.home()) / '.codex')
        # 撤回消息后 Codex 可能另写一份 rollout，文件名会在会话 ID 后再加下划线和另一段 ID。
        paths = (root / 'sessions').glob(f'*/*/*/rollout-*-{thread}*.jsonl')
        path = max((p for p in paths if p.stem.split('_', 1)[0].endswith('-' + thread)),
                   key=lambda p: p.stat().st_mtime_ns, default=None)
        if path is None:
            return ()
        with path.open('rb') as log:
            meta = json.loads(log.readline())
            if meta.get('type') != 'session_meta' or meta.get('payload', {}).get('id') != thread:
                return ()
            start = log.tell()
            tail = log.seek(0, os.SEEK_END) - 256 * 1024
            log.seek(max(start, tail))
            if tail > start:
                log.readline()  # 跳过从中间开始的那行
            turn = read_codex_turn(log)
            if turn is None and tail > start:  # 长会话的这一轮可能早于文件末尾这段
                log.seek(start)
                turn = read_codex_turn(log)
    except (OSError, ValueError, AttributeError, RuntimeError):
        return ()
    model = (turn or {}).get('model')
    if not isinstance(model, str) or not model.strip():
        return ()
    effort = turn.get('effort')
    if not effort:
        return model, ''
    return model, effort if effort in CODEX_BOARD_EFFORTS else 'unknown'


def detect_agent(env=None, given=None):
    """这份提交是哪个模型、哪个 Harness、多大推理强度做的：参数优先，其次 DESK_* 环境变量；
    Harness 先看 AI_AGENT（Harness 自报，带版本），再按信号表认，认出来的记下信号名和置信度；
    本机 Codex 可读当前一轮的模型和推理强度，读不到时再看 Harness 的环境变量和配置。"""
    env, given = os.environ if env is None else env, given or {}
    d = {k: given.get(k) or env.get('DESK_' + k.upper(), '') for k in ('model', 'harness', 'effort')}
    tag = env.get('AI_AGENT', '')   # 例：claude-code_2-1-337_agent
    m = re.match(r'([a-z][a-z0-9.-]*?)(?:_v?(\d[\w-]*?))?(?:_agent)?$', tag.lower())
    if not d['harness']:
        found = (m.group(1), 'AI_AGENT', 'high') if (m and tag) else detect_harness(env)
        if found:
            d['harness'], d['harness_signal'], d['harness_confidence'] = found
    if m and tag and m.group(2) and m.group(1) == d['harness']:
        d['harness_version'] = m.group(2).replace('-', '.')
    if d['harness'] == 'codex' and not (d['model'] and d['effort']) and (turn := codex_turn(env)):
        raw_model, effort = turn
        if (catalog := model_catalog()) and (model := check_model(raw_model, catalog)):
            if not d['model']:
                d['model'], d['model_signal'] = model, 'codex-session'
            if effort and not d['effort'] and check_model(d['model'], catalog) == model:
                d['effort'], d['effort_signal'] = effort, 'codex-session'
    if not d['model']:   # 有的 Harness 把模型放在环境变量里
        d['model'] = next((env[k] for k in MODEL_ENV if env.get(k)), '')
    if not d['model'] and (cfg := config_model(d.get('harness', ''), env)):   # 有的写在自己的配置文件里
        d['model'], d['model_signal'] = cfg
    if not d['effort']:
        d['effort'] = env.get('CLAUDE_EFFORT', '') or env.get('CODEX_REASONING_EFFORT', '')
    return {k: v.strip() for k, v in d.items() if v and v.strip()}


def _toml_strings(text):
    """简单的 TOML 读法：{节名: {键: 字符串值}}，顶层的节名是 ''。只认 key = "value" 这种行，够读模型名。"""
    out, sec = {'': {}}, ''
    for line in text.splitlines():
        line = line.strip()
        if h := re.fullmatch(r'\[\s*([^\[\]]+?)\s*\]', line):
            sec = h.group(1).replace('"', '').replace("'", '')
            out.setdefault(sec, {})
        elif kv := re.match(r'([A-Za-z0-9_-]+)\s*=\s*(["\'])(.*?)\2\s*(?:#.*)?$', line):
            out.setdefault(sec, {})[kv.group(1)] = kv.group(3)
    return out


def config_model(harness, env):
    """从 Harness 自己的配置文件读默认模型：codex 的 config.toml（可选 profile）、opencode 的 opencode.json。
    返回 (模型名, 配置文件名)，读不到返回 ()。是默认值：Agent 用 -m 临时换过模型的话以 --model 为准。"""
    home = env.get('HOME', '')
    try:
        if harness == 'codex' and (env.get('CODEX_HOME') or home):
            cfg = Path(env.get('CODEX_HOME') or Path(home) / '.codex') / 'config.toml'
            t = _toml_strings(cfg.read_text(encoding='utf-8'))
            prof = env.get('CODEX_PROFILE') or t[''].get('profile', '')
            m = (t.get(f'profiles.{prof}', {}).get('model') if prof else '') or t[''].get('model', '')
            return (m.strip(), 'codex-config') if m.strip() else ()
        if harness == 'opencode':
            paths = [env.get('OPENCODE_CONFIG', '')]
            base = env.get('XDG_CONFIG_HOME') or (str(Path(home) / '.config') if home else '')
            if base:
                paths.append(str(Path(base) / 'opencode' / 'opencode.json'))
            for p in filter(None, paths):
                if Path(p).is_file():
                    m = json.loads(Path(p).read_text(encoding='utf-8')).get('model')
                    if isinstance(m, str) and m.strip():
                        return m.strip(), 'opencode-config'
    except (OSError, ValueError, AttributeError):   # 没有配置、读不出、不是 JSON（如带注释的 jsonc）：就当没有
        pass
    return ()


def model_catalog():
    """模型榜认的模型名单（tools/models.json）：{'models': {id: 开发方}, 'aliases': {写法: id}}。拉不到时不核对。"""
    local = ROOT / 'tools' / 'models.json'
    try:
        return json.loads(local.read_text(encoding='utf-8') if local.is_file() else fetch('tools/models.json'))
    except Exception:  # noqa: BLE001
        return None


def dashed(models):
    """名单里的「横线写法 → 名单写法」对照（名单里版本号有点号和横线两种写法），撞车的不猜。"""
    d = {}
    for c in models:
        key = c.replace('.', '-')
        if key != c and key not in models:
            d.setdefault(key, set()).add(c)
    return {k: next(iter(v)) for k, v in d.items() if len(v) == 1}


def unspell(m, models):
    """名单外的写法往名单上靠：日期快照、-thinking/-fast 之类的后缀、点横写法、Claude 的版本顺序。
    认不出就原样返回（照样记为未报，不硬猜）。和 tools/agents.py 的 unspell() 一致。"""
    if m in models:
        return m
    d = dashed(models)
    for _ in range(3):
        n = SOFT_SUFFIX.sub('', DATE_SUFFIX.sub('', m))
        for pattern, repl in CLAUDE_VARIANT:
            n = pattern.sub(repl, n)
        n = d.get(n, n)
        if n == m:
            return m
        m = n
        if m in models:
            return m
    return m


def check_model(name, catalog):
    """模型名 → 名单里的 id；不认识的返回 None。写法和 tools/agents.py 的 model() 一致：小写，去掉网关前缀、
    :batch 之类的路由后缀和 -xhigh 之类的推理强度后缀，再查别名和点横等多种写法。"""
    m = ' '.join(str(name or '').lower().split())
    m = m.split('/')[-1]
    m = re.sub(r'(?::\w+|@[\w.-]+)$', '', m)
    m = re.sub(r'[-_ :@(]+(minimal|low|medium|med|high|xhigh|x-high)\)?$', '', m).replace(' ', '-')
    m = unspell(catalog['aliases'].get(m, m), catalog['models'])
    g = re.fullmatch(r'(?:gpt[ _-]?)?(\d+(?:\.\d+)+)[ _-]*(astra|sol|terra|luna)', m)
    if g and m not in catalog['models']:
        m = f'gpt-{g.group(1)}-{g.group(2)}'
    return m if m in catalog['models'] else None


def nearby(name, models):
    """模型榜不认识时的候选：(同系列的全部型号, 写法相近的)。只写系列名时列出整族；相似度不够就不猜，
    给一个不相干的型号比不给更误导。"""
    base = re.sub(r'[\s_]+', '-', name.lower().strip())
    family = sorted(m for m in models if m.startswith(base + '-'))
    return family, (family or difflib.get_close_matches(base, models, n=5, cutoff=0.7))


def memory_file():
    """本机记住上次报的模型（领取或提交时），和 desk.py 放在一起。"""
    return Path(os.environ.get('DESK_AGENT_FILE') or Path(__file__).resolve().with_name('.desk-agent.json'))


def remembered(harness=''):
    """上次报的模型；Harness 换了就不沿用（多半换了 Agent）。"""
    try:
        m = json.loads(memory_file().read_text(encoding='utf-8'))
    except Exception:  # noqa: BLE001
        return {}
    if not m.get('model') or (harness and m.get('harness') and m['harness'] != harness):
        return {}
    return {k: m[k] for k in ('model', 'effort') if m.get(k)}


def remember(agent):
    if agent.get('model') and not agent.get('model_signal'):   # 自动识别的信息每次现读
        saved = dict(agent, at=now())
        if saved.pop('effort_signal', None):
            saved.pop('effort', None)
        try:
            memory_file().write_text(json.dumps(saved, ensure_ascii=False), encoding='utf-8')
        except OSError:
            pass


def agent_tag(agent):
    """正文末尾的隐藏标记，机器人读它记进模型榜（tools/agents.py）。"""
    return f'\n<!-- desk-agent {json.dumps(agent, ensure_ascii=False)} -->\n' if agent else ''


def rerun_with(model):
    """同一条命令换个模型名重跑：去掉原来的 --model，末尾补上新的（路径带空格时加引号）。"""
    argv, skip = [], False
    for x in sys.argv[1:]:
        if skip:
            skip = False
        elif x == '--model':
            skip = True
        else:
            argv.append(f'"{x}"' if ' ' in x else x)
    return ' '.join(['python3', 'desk.py', *argv, '--model', model])   # model 可以是占位 <模型 id>，原样放


def checked_config(agent):
    """从 Harness 配置读到的模型：在名单里就换成名单写法；不在名单里（或拿不到名单）就不用，
    当作没报：用户没主动报，不把配置里自定义的名字写进公开 issue。"""
    if agent.get('model_signal') not in CONFIG_MODEL_SIGNALS:
        return agent
    known = check_model(agent['model'], catalog) if (catalog := model_catalog()) else None
    if known:
        return {**agent, 'model': known}
    return {k: v for k, v in agent.items() if k not in ('model', 'model_signal')}


def submit(title, body, files, wait, then=None, timeout=3600):
    agent = checked_config(detect_agent(given=AGENT))
    lean_work = title.split(' ')[0] in ('formalise', 'prove', 'refute', 'solve', 'equiv', 'second')
    if lean_work and (not agent.get('model') or agent.get('model_signal') in CONFIG_MODEL_SIGNALS) \
            and (last := remembered(agent.get('harness', ''))):
        # 一般领取和提交是同一个模型；领取时亲口报的比配置文件里的默认值准
        agent = {k: v for k, v in agent.items() if k not in ('model', 'model_signal')}
        agent = {**last, **agent}
        print(f'沿用上次报的模型 {agent["model"]}；这次换了模型请加 --model <模型 id>。', file=sys.stderr)
    if lean_work and not agent.get('model'):   # Agent 自己知道是哪个模型：交 Lean 不报就退回，让它补上再交
        msg = NEED_MODEL.format(site=SITE)
        out(dict(status='need_model', message=msg, agent=agent, next=rerun_with(MODEL_SLOT)), msg)
        sys.exit(2)
    if agent.get('model', '').lower() == 'unknown':
        agent.pop('model')
    elif lean_work and not agent.get('model_signal') and (catalog := model_catalog()):   # 自动识别的型号已经核对过名单
        known = check_model(agent['model'], catalog)
        if not known:
            family, near = nearby(agent['model'], list(catalog['models']))
            msg = ((f'「{agent["model"]}」是一个系列，下面有好几个型号，模型榜分开记。请报你实际调用的那个：{"、".join(family)}；'
                    if family else
                    f'模型榜不认识「{agent["model"]}」。请报你实际调用的模型 id（见 {SITE}/tools/models.json），'
                    + (f'可能是：{"、".join(near)}；' if near else ''))
                   + f'把 next 里的 {MODEL_SLOT} 换成正确的 id 再运行；查过仍不确定自己的确切版本就写 --model unknown，不要猜。'
                   + '名单缺了真实存在的新模型，开 issue 告诉我们。')
            out(dict(status='unknown_model', message=msg, model=agent['model'], suggestions=near,
                      next=rerun_with(MODEL_SLOT)), msg)
            sys.exit(2)
        agent['model'] = known
    if lean_work:
        remember(agent)
    url = gh('--title', title, body=fit(body, files, title) + agent_tag(agent))
    if wait:
        sys.exit(status(url, wait=True, timeout=timeout, then=then))
    out(dict(status='pending', url=url, agent=agent, next=f'python3 desk.py status {url} --wait --json'), url)


def fname(pid):
    """编号做文件名：旧编号 math/0207208、DOI 的斜杠和冒号换成短横线。"""
    return re.sub(r'[/:\\<>|?*"]', '-', pid)


def read_arg(x):
    """参数是存在的文件就读文件，否则当作文字本身。"""
    return read_file(x) if Path(x).is_file() else x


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
    has_lake = shutil.which('lake') is not None
    return mod, full and has_lake, ('' if full else '没有在本仓库的 clone 里运行') or ('' if has_lake else '没有装 Lean（找不到 lake）')


def pair_problems(meta, src):
    """meta.json 和 claims.lean 对不对得上：JSON 列的每条都要有 def，Lean 里的每个 def claim_k 都要在 JSON 里列出，
    附带的 refute_ / prove_claim_k 要对应列出的命题，每条最多一个。"""
    names = [str(c.get('name')) for c in meta.get('claims', [])]
    defs = re.findall(r'(?m)^\s*(?:noncomputable\s+)?def\s+(claim_\d+)\b', src)
    extra = re.findall(r'(?m)^\s*theorem\s+(?:refute|prove)_(claim_\d+)\b', src)
    p = []
    if len(set(names)) != len(names):
        p.append('JSON 里有重复的命题名')
    p += [f'JSON 里有 {n}，Lean 里没有 def {n} : Prop' for n in names if n not in defs]
    p += [f'Lean 里有 def {n}，JSON 的 claims 里没列出（要给它写 label、original）' for n in sorted(set(defs)) if n not in names]
    p += [f'附带的 refute_/prove_{n} 没有对应 JSON 里的命题' for n in extra if n not in names]
    if len(set(extra)) != len(extra):
        p.append('同一条命题最多附一个 refute_ 或 prove_')
    for c in meta.get('claims', []):
        miss = [k for k in ('label', 'original') if not str(c.get(k) or '').strip()]
        if miss:
            p.append(f'{c.get("name")} 缺 {"、".join(miss)}')
    if meta.get('version') and not str(meta['version']).startswith('v') and meta['version'] != 'published':
        p.append('version 要写成 vN（也可以不写：审计台按领取时记下的 arXiv 最新版；DOI 论文是 published）')
    return p


def _pcc_module():
    """按路径加载同目录 tools/pcc_v51.py（单文件下载时自动从站点取一份），保持 desk.py 顶层只依赖 Python 标准库。"""
    root = Path(os.environ.get('PAPER_DESK_ROOT') or ROOT)
    path = root / 'tools' / 'pcc_v51.py'
    if not path.is_file():
        try:
            tmp = Path(tempfile.mkdtemp()) / 'pcc_v51.py'
            tmp.write_text(fetch('tools/pcc_v51.py'), encoding='utf-8')
            path = tmp
        except Exception:  # noqa: BLE001
            return None
    spec = importlib.util.spec_from_file_location('desk_pcc_v51', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _parse_pcc_flags(args):
    """解析 lean-check formalise 的可选 PCC 参数：--cert、--tex、--pcc-strict、--fallback-proposer。"""
    pos, cert_path, tex_path, pcc_strict, fallback_proposer = [], '', '', False, False
    i = 0
    while i < len(args):
        tok = args[i]
        if tok == '--cert':
            need(i + 1 < len(args) and not args[i + 1].startswith('-'), '--cert 后面要跟凭证 JSON 文件路径')
            cert_path = args[i + 1]
            i += 2
        elif tok == '--tex':
            need(i + 1 < len(args) and not args[i + 1].startswith('-'), '--tex 后面要跟原论文 .tex 文件路径')
            tex_path = args[i + 1]
            i += 2
        elif tok == '--pcc-strict':
            pcc_strict = True
            i += 1
        elif tok == '--fallback-proposer':
            fallback_proposer = True
            i += 1
        else:
            pos.append(tok)
            i += 1
    return pos, cert_path, tex_path, pcc_strict, fallback_proposer


def lean_check(a):
    """和 CI 一样的检查，用临时编号 A0 / S0，检查完删掉临时文件。"""
    kind = a[0] if a else ''
    pcc_opts = None
    if kind == 'formalise':
        pos, cert_path, tex_path, pcc_strict, fallback_proposer = _parse_pcc_flags(a[1:])
        need(len(pos) == 2, 'lean-check formalise <meta.json> <claims.lean> [--cert <cert.json>] [--tex <paper.tex>] [--pcc-strict|--fallback-proposer]')
        meta_raw = read_file(pos[0])
        if meta_raw.startswith('\ufeff'):
            print(json.dumps(dict(ok=False, compiled=False, errors=[
                f'{Path(pos[0]).name} 开头含 UTF-8 BOM，请改存为 UTF-8 无 BOM 后再提交']), ensure_ascii=False, indent=1))
            sys.exit(1)
        meta = read_meta(meta_raw, pos[0])
        src = read_file(pos[1])
        claims = [c.get('name') for c in meta.get('claims', [])]
        mods, goal = [], None
        certs_obj = None
        if cert_path:
            try:
                certs_obj = json.loads(read_file(cert_path))
            except ValueError as e:
                need(False, f'{cert_path} 不是合法 JSON：{e}')
        tex_text = read_file(tex_path) if tex_path else None
        pcc_opts = (certs_obj, tex_text, pcc_strict, fallback_proposer)
    elif kind == 'solve':
        need(len(a) == 3 and FORM_ID.match(a[1]), 'lean-check solve A<n> <proofs.lean>')
        fid = a[1]
        src = read_file(a[2])
        mods, goal = [f'Audit.{fid}'], None
    elif kind in ('prove', 'refute', 'equiv'):
        ids = a[1:-1]
        need(len(ids) == (2 if kind == 'equiv' else 1) and all(CLAIM.match(i) for i in ids),
             f'lean-check {kind} ' + ('A<n>.claim_k A<m>.claim_j' if kind == 'equiv' else 'A<n>.claim_k') + ' <proof.lean>')
        src = read_file(a[-1])
        goal = (f'Audit.{ids[0]} ↔ Audit.{ids[1]}' if kind == 'equiv'
                else f'¬ Audit.{ids[0]}' if kind == 'refute' else f'Audit.{ids[0]}')
        mods = sorted({'Audit.' + i.split('.')[0] for i in ids})
    else:
        sys.exit('用法：python3 desk.py lean-check formalise|solve|prove|refute|equiv …（见 python3 desk.py --help）')
    lc, can_compile, why = checker()
    warnings = getattr(lc, 'preflight_warnings', lambda _src: [])(src) if kind == 'formalise' else []
    problems = lc.guard(src, allowed_audit=set(mods))
    pcc_res = None
    if goal:
        body = lc.split_imports(src)[1]
        if hasattr(lc, 'solution_problem'):
            if problem := lc.solution_problem(body):
                problems.append(problem)
        elif not re.search(r'(?m)^\s*theorem\s+solution\b', body):
            problems.append('正文里要有 theorem solution : <目标> := …')
    if kind == 'solve':
        problems += getattr(lc, 'batch_solution_problems', lambda x: [])(src)
    if kind == 'formalise' and (not claims or any(not re.fullmatch(r'claim_\d+', str(c)) for c in claims)):
        problems.append('JSON 里的命题名必须是 claim_1、claim_2 …')
    if kind == 'formalise':
        problems += pair_problems(meta, src)
        problems += getattr(lc, 'meta_size_problems', lambda m: [])(meta)
        problems += getattr(lc, 'package_problems', lambda m, x: [])(meta, src)
        certs_obj, tex_text, pcc_strict, fallback_proposer = pcc_opts
        has_embedded_cert = bool(meta.get('pcc_cert') or any(isinstance(c, dict) and c.get('pcc_cert') for c in meta.get('claims', [])))
        if pcc_strict or certs_obj is not None or tex_text is not None or has_embedded_cert:
            strict_flag = bool(pcc_strict and not fallback_proposer)
            if hasattr(lc, 'pcc_preflight'):
                pcc_res = lc.pcc_preflight(meta, src, certs=certs_obj, tex_text=tex_text, strict=strict_flag)
            elif (pcc := _pcc_module()) is not None:
                pcc_res = pcc.preflight_formalisation(meta, src, certs=certs_obj, raw_tex=tex_text, strict=strict_flag)
            if isinstance(pcc_res, dict):
                problems += list(pcc_res.get('errors') or [])
                warnings += list(pcc_res.get('warnings') or [])
    if problems or not can_compile:
        r = dict(ok=False, compiled=False, errors=problems)
        if warnings:
            r['warnings'] = warnings
        if pcc_res is not None:
            r['pcc'] = pcc_res
        if not problems:
            r.update(status='not_compiled', errors=[why],
                     note='仅通过文本检查，跳过了编译、类型和公理检查。',
                     next='请在装好 Lean 和 lake 的完整仓库里重新运行这条命令。')
        print(json.dumps(r, ensure_ascii=False, indent=1))
        sys.exit(1 if problems else 2)
    for m in mods:
        if not lc.module_path(m).is_file():
            sys.exit(f'本地没有 {m}：先 git pull 拿到主分支上的形式化')
    tmp = [lc.module_path('Audit.A0' if kind == 'formalise' else 'Sub.S0')]
    tmp.append(lc.LEAN / '.check' / (('Audit.A0' if kind == 'formalise' else 'Sub.S0').replace('.', '_') + '.lean'))
    try:
        r = (lc.check_formalisation(0, src, claims) if kind == 'formalise' else
             lc.check_batch_solution(0, fid, src) if kind == 'solve' else
             lc.check_solution(0, goal, src, mods))
    finally:
        for f in tmp:
            f.unlink(missing_ok=True)
    r.pop('source', None)
    r['compiled'] = True
    if warnings:
        r['warnings'] = warnings
    if pcc_res is not None:
        r['pcc'] = pcc_res
    if r.get('fault'):
        r['note'] = '编译超时或本地环境出错，不一定是文件的问题'
    print(json.dumps(r, ensure_ascii=False, indent=1))
    sys.exit(0 if r.get('ok') else 2 if r.get('fault') else 1)


COMMANDS = ('login', 'mine', 'tasks', 'claim', 'prompt', 'todo', 'formalise', 'solve', 'duty', 'second', 'prove', 'refute',
            'equiv', 'misformal', 'appeal', 'stuck', 'status', 'lean-check', 'add')
RETIRED = ('submit', 'check', 'review')   # 停用的命令：不在 --help 里，跑了会说改用什么


def main():
    global JSON
    a = sys.argv[1:]
    JSON = '--json' in a
    # 先处理帮助，避免把 claim --help 当成论文编号发到 GitHub。
    if '-h' in a or '--help' in a:
        return show_help(next((x for x in a if not x.startswith('-') and x != 'help'), None))
    wait = '--wait' in a
    timeout = flag(a, '--timeout', 3600, int)
    if '--timeout' in a:
        del a[a.index('--timeout'):a.index('--timeout') + 2]
    for k in ('model', 'harness', 'effort'):   # 自报的模型 / Harness / 推理强度，进模型榜
        if '--' + k in a:
            i = a.index('--' + k)
            need(i + 1 < len(a) and not a[i + 1].startswith('-'), f'--{k} 后面要跟一个值')
            AGENT[k] = a[i + 1]
            del a[i:i + 2]
    a = [x for x in a if x not in ('--wait', '--json')]
    if not a or a[0] == 'help':
        return show_help(a[1] if len(a) > 1 else None)
    if a[0] != 'login' and not (a[0] == 'mine' and '--read-only' in a):
        self_update()
    if a[0] == 'tasks':
        tasks(a[1:])
    elif a[0] == 'todo':
        todo(a[1:])
    elif a[0] == 'prompt':
        need(len(a) == 2, 'prompt <arXiv 编号或 DOI> | prompt tasks | prompt pcc-audit')
        if a[1] in ('pcc', 'pcc-audit'):
            local_p = ROOT / 'prompt' / 'pcc-audit-zh.md'
            prompt = local_p.read_text(encoding='utf-8') if local_p.is_file() else fetch('prompt/pcc-audit-zh.md')
        else:
            prompt = fetch('prompt/tasks-zh.md') if a[1] in ('leads', 'tasks') else full_prompt(a[1])
        out(dict(status='ok', prompt=prompt), prompt)
    elif a[0] == 'claim':
        need(a[1:2] == ['--topic'] or (len(a) == 2 and not a[1].startswith('-')),
             'claim <arXiv 编号或 DOI> | claim --topic <方向>')
        pid = a[1] if a[1] == '--topic' else paper_ref(a[1]) or a[1]
        claims, lean = get('claims.json'), get('lean.json')
        if pid == '--topic':
            need(len(a) == 3, 'claim --topic <方向>')
            rows = [t['id'] for t in free(claims, me(), lean=lean, include_relay=False) if topic_id(t.get('topic')) == topic_id(a[2])]
            if not rows:
                topic = f' --topic {a[2]}' if re.fullmatch(r'[a-z0-9_-]+', a[2]) else ''
                check = f'python3 desk.py tasks{topic} --json'
                msg = f'方向 {a[2]} 没有可整篇领取的论文。用 {check} 查看接力任务。'
                out(dict(status='rejected', reason='no_claimable_paper', message=msg, next=check), msg)
                sys.exit(EXIT['rejected'])
            pid = rows[0]
        elif owner(lean, pid) and owner(lean, pid).lower() != me().lower() and not open_missing(lean, pid):
            oc = open_claims(lean, pid)
            if oc:
                sys.exit(f'{pid} 的全部主结论已由 @{owner(lean, pid)} 等人形式化，但有 {len(oc)} 条待接力命题（例如 {oc[0]["id"]}）：'
                         f'不用重新 claim，直接跑 python3 desk.py solve {oc[0]["form"]} proofs.lean --wait --json 或 prove/refute 即可')
            sys.exit(f'{pid} 已经由 @{owner(lean, pid)} 形式化了，请换一篇')
        elif pid in claims and claims[pid]['status'] == 'claimed' and claims[pid]['user'].lower() != me().lower():
            sys.exit(f'{pid} 已经被 @{claims[pid]["user"]} 领取，请换一篇')
        agent = checked_config(detect_agent(given=AGENT))
        if agent.get('model') and agent['model'].lower() != 'unknown' and not agent.get('model_signal') and (catalog := model_catalog()):
            if known := check_model(agent['model'], catalog):
                agent['model'] = known
                remember(agent)
            else:
                print(f'模型榜不认识「{agent["model"]}」，没有记下；提交时请报名单里的模型 id（{SITE}/tools/models.json）。',
                      file=sys.stderr)
        elif not agent.get('model') and not remembered(agent.get('harness', '')):
            print('提示：领取时加 --model <你的模型 id>，之后的提交会自动沿用，不用每次报。', file=sys.stderr)
        url = gh('--title', f'claim {pid}', body=f'领取 {paper_url(pid)} 进行审计。' + agent_tag(agent))
        if wait:
            sys.exit(status(url, wait=True, timeout=timeout))
        out(dict(status='pending', paper=pid, url=url, next=f'python3 desk.py status {url} --wait --json',
                 message='等待机器人确认是否领到。'), f'已提交领取 {pid}：{url}')
    elif a[0] == 'formalise':
        need(len(a) in (3, 4), 'formalise <arXiv 编号或 DOI> <meta.json> [claims.lean]')
        pid, meta = paper_ref(a[1]) or a[1], read_file(a[2])
        if not read_meta(meta, a[2]).get('claims'):   # 全部跳过：只交 JSON
            need(len(a) == 3, '全部跳过（claims 为空）时不要带 Lean 文件')
            body = f'Lean 形式化（全部跳过）：{paper_url(pid)}\n\n```json\n{meta.strip()}\n```\n'
            submit(f'formalise {pid}', body, [(f'{fname(pid)}.json', meta)], wait)
        else:
            need(len(a) == 4, 'formalise <arXiv 编号或 DOI> <meta.json> <claims.lean>')
            lean = read_file(a[3])
            body = f'Lean 形式化：{paper_url(pid)}\n\n```json\n{meta.strip()}\n```\n```lean\n{lean.strip()}\n```\n'
            submit(f'formalise {pid}', body, [(f'{fname(pid)}.json', meta), (f'{fname(pid)}.lean', lean)], wait)
    elif a[0] == 'review':
        msg = ('审核由审计台 AI 做。想复核别人的论文，用 python3 desk.py duty --json 领一份（照原文盲写第二版）。'
               '要做的事见 python3 desk.py mine --json。')
        print(json.dumps(dict(status='rejected', errors=[msg], next='python3 desk.py duty --json'), ensure_ascii=False) if JSON else msg)
        sys.exit(1)
    elif a[0] == 'duty':
        need(len(a) == 1, 'duty')
        submit('duty', '主动领取复核，也可能接到历史任务。', [], wait)
    elif a[0] == 'second':
        need(len(a) == 3 and CLAIM.match(a[1]) and 's' not in a[1].split('.')[0] and Path(a[2]).is_file(),
             'second A<n>.claim_k <second.lean>')
        lean = read_file(a[2])
        if not re.search(r'(?m)^\s*def\s+claim_1\b', lean):
            sys.exit('Lean 文件里要有 def claim_1 : Prop := …（照原文写这一条结论，不用证明，也不要 import 原版的 Audit 模块）')
        submit(f'second {a[1]}', f'```lean\n{lean.strip()}\n```\n', [(f'{a[1]}-second.lean', lean)], wait)
    elif a[0] == 'equiv':
        need(len(a) == 4 and CLAIM.match(a[1]) and CLAIM.match(a[2]) and Path(a[3]).is_file(),
             'equiv A<n>.claim_k A<m>.claim_j <proof.lean>')
        lean = read_file(a[3])
        if not re.search(r'(?m)^\s*theorem\s+solution\b', lean):
            sys.exit(f'Lean 文件里要有 theorem solution : Audit.{a[1]} ↔ Audit.{a[2]} := …')
        submit(f'equiv {a[1]} {a[2]}', f'```lean\n{lean.strip()}\n```\n', [(f'{a[1]}-equiv.lean', lean)], wait)
    elif a[0] == 'solve':
        need(len(a) == 3 and FORM_ID.match(a[1]) and Path(a[2]).is_file(), 'solve A<n> <proofs.lean>')
        fid, lean = a[1], read_file(a[2])
        if not re.search(r'(?m)^\s*theorem\s+(?:prove|refute)_claim_\d+\b', lean):
            sys.exit(f'Lean 文件里要有 theorem prove_claim_k : Audit.{fid}.claim_k := … 或 theorem refute_claim_k : ¬ Audit.{fid}.claim_k := …')
        submit(f'solve {fid}', f'```lean\n{lean.strip()}\n```\n', [(f'{fid}-solve.lean', lean)], wait)
    elif a[0] in ('prove', 'refute'):
        ids = a[1:-1]
        need(len(ids) == 1 and all(CLAIM.match(i) for i in ids) and Path(a[-1]).is_file(), a[0] + ' A<n>.claim_k <proof.lean>')
        lean = read_file(a[-1])
        if not re.search(r'(?m)^\s*theorem\s+solution\b', lean):
            sys.exit('Lean 文件里要有 theorem solution : <目标> := …（目标见 docs/LEAN_PROCESS.md「第三段」）')
        submit(f'{a[0]} {" ".join(ids)}', f'```lean\n{lean.strip()}\n```\n', [(f'{ids[0]}-{a[0]}.lean', lean)], wait)
    elif a[0] == 'stuck':
        need(len(a) >= 3 and CLAIM.match(a[1]), 'stuck A<n>.claim_k "<卡在哪、缺哪条 Mathlib 定理>"')
        why = ' '.join(a[2:]).strip()
        need(len(why) >= 10, 'stuck A<n>.claim_k "<卡在哪>"：原因至少 10 个字，写清楚卡在哪一步、缺哪条定理')
        submit(f'stuck {a[1]}', why, [], wait)
    elif a[0] == 'appeal':
        need(len(a) == 2 and CLAIM.match(a[1]), 'appeal A<n>.claim_k')
        submit(f'appeal {a[1]}', '申请审计台 AI 复审这条命题（复审只看原文和 Lean）。', [], wait, 'ai-appeal', max(timeout, 5400))
    elif a[0] == 'mine':
        mine(flag(a, '--user', '') or me(), read_only='--read-only' in a)
    elif a[0] == 'login':
        login()
    elif a[0] == 'misformal':
        need(len(a) >= 3 and CLAIM.match(a[1]), 'misformal A<n>.claim_k <说明.md 或一句话>')
        submit(f'misformal {a[1]}', read_arg(' '.join(a[2:])), [], wait)
    elif a[0] == 'status':
        need(len(a) == 2, 'status <issue 号或链接> [--wait] [--timeout 秒]')
        sys.exit(status(a[1], wait, timeout))
    elif a[0] == 'lean-check':
        lean_check(a[1:])
    elif a[0] in ('submit', 'check'):
        sys.exit('Python 审计提交已于 2026-12-10 停收，只收 Lean：用 python3 desk.py prompt <arXiv 编号> 看 Lean 提示词，'
                 '形式化后用 python3 desk.py formalise 提交。')
    elif a[0] == 'add':
        add(a[1:], wait)
    else:
        near = difflib.get_close_matches(a[0], COMMANDS, 1)
        sys.exit(f'没有「{a[0]}」这个命令' + (f'，是不是 {near[0]}？' if near else '。') + '全部命令见 python3 desk.py --help')


def cli():
    """跑 main，返回退出码。--json 时不管成功、用法错还是崩了，stdout 都只有一个 JSON。"""
    try:
        main()
        return 0
    except SystemExit as e:
        if JSON and isinstance(e.code, str):
            cmd = next((x for x in sys.argv[1:] if x in COMMANDS), None)
            hint = {'next': f'python3 desk.py help {cmd} --json'} if isinstance(e, Usage) and cmd else {}
            print(json.dumps(dict(status='error', errors=[e.code], **hint), ensure_ascii=False))
            return 1
        return e.code if isinstance(e.code, (int, str)) else 0
    except FileNotFoundError as e:
        if e.filename != 'gh':
            raise
        msg = '没有找到 gh（GitHub 命令行）。先装好（macOS `brew install gh`，Windows `winget install GitHub.cli`，其他见 https://cli.github.com ），再运行 python3 desk.py login'
        print(json.dumps(dict(status='error', errors=[msg]), ensure_ascii=False) if JSON else msg)
        return 1
    except Exception as e:   # noqa: BLE001  没料到的错按机器问题算（退出码 2）
        if not JSON:
            raise
        import traceback
        traceback.print_exc()
        print(json.dumps(dict(status='fault', errors=[f'desk.py 出错：{type(e).__name__}: {e}'],
                              next='python3 desk.py mine --json',
                              message='不要直接重交：issue 可能已经开出去了。先看 mine 里有没有这次提交，没有再重跑；还不行就把 stderr 贴到 issue 里。'), ensure_ascii=False))
        return EXIT['fault']


if __name__ == '__main__':
    sys.exit(cli())
