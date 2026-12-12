"""模型榜：每份提交是哪个模型、哪个 Harness（Agent 外壳）、多大推理强度做的。

参与者的 desk.py 在 issue 正文末尾加一行隐藏标记（自报，审计台不验证）：
  <!-- desk-agent {"model": "gpt-6.2-sol", "harness": "codex", "harness_version": "1.2.3", "effort": "xhigh"} -->
机器人记录提交时用 agent_of() 读出并统一写法，存在形式化 / 证明 / 报告的记录上；
lean_desk.credits() 给每行 Lean 分带上它，board() 汇总成 data/agents.json：
模型榜（行）、Harness 榜（列）和两者的矩阵。没报的算「未报」，不猜。
"""
import json, re
from pathlib import Path

TAG = re.compile(r'<!--\s*desk-agent\s+(\{.*?\})\s*-->', re.S)
UNKNOWN = 'unknown'
EFFORTS = ('minimal', 'low', 'medium', 'high', 'xhigh', 'max')
# 已知的 Harness；不在表里的记为 other（防止随手写的名字把榜单拆碎）。改这张表时同时改 desk.py 的 HARNESSES。
HARNESSES = (
    'claude-code', 'codex', 'cursor', 'gemini-cli', 'opencode', 'kimi-code', 'qwen-code', 'minimax-code', 'zcode',
    'stepcode', 'trae', 'codebuddy', 'qoder', 'lingma', 'comate', 'github-copilot', 'windsurf', 'cline', 'roo-code',
    'kilo-code', 'continue', 'aider', 'goose', 'amp', 'antigravity', 'chatgpt', 'claude-app', 'other',
)
HARNESS_ALIASES = {
    'claude': 'claude-code', 'claudecode': 'claude-code', 'claude-desktop': 'claude-code',
    'codex-cli': 'codex', 'openai-codex': 'codex', 'cursor-agent': 'cursor', 'gemini': 'gemini-cli',
    'copilot': 'github-copilot', 'step': 'stepcode', 'step-code': 'stepcode', 'kimi-cli': 'kimi-code',
    'qwen': 'qwen-code', 'qwen-cli': 'qwen-code', 'claude.ai': 'claude-app', 'chatgpt-app': 'chatgpt',
}
# 同一个模型的不同写法。键是去掉网关前缀、推理强度后缀之后的小写名字。
MODEL_ALIASES = {
    'opus-5.5': 'claude-opus-5-5', 'claude-opus-5.5': 'claude-opus-5-5',
    'sonnet-5.5': 'claude-sonnet-5-5', 'claude-sonnet-5.5': 'claude-sonnet-5-5',
    'haiku-5.5': 'claude-haiku-5-5', 'claude-haiku-5.5': 'claude-haiku-5-5',
    'fable-5.2': 'claude-fable-5-2', 'claude-fable-5.2': 'claude-fable-5-2',
    'opus': 'claude-opus', 'sonnet': 'claude-sonnet',
    'step5': 'step-5', 'step-5-thesis': 'step-5', 'step5-thesis': 'step-5', 'step5-thesis/step-5': 'step-5',
    'k3.1-pro': 'kimi-k3.1-pro',
}
# 认的模型名单（模型 id → 开发方）和别名，移植自 goldbach-proofs（Apache-2.0）；tools/sync_models.py 维护。
_CATALOG = json.loads((Path(__file__).resolve().with_name('models.json')).read_text(encoding='utf-8'))
CATALOG = _CATALOG['models']
MODEL_ALIASES = {**MODEL_ALIASES, **_CATALOG['aliases']}
# GPT 的 astra / sol / terra / luna 档，各种写法归成 gpt-<版本>-<档>（同 goldbach-proofs 的 GPT_VARIANT）
GPT_VARIANT = re.compile(r'(?:gpt[ _-]?)?(\d+(?:\.\d+)+)[ _-]*(astra|sol|terra|luna)')
GATEWAYS = re.compile(r'^(?:openrouter|aws|bedrock|vertex|vertex_ai|azure|azure_ai|together|fireworks|groq|siliconflow|'
                      r'huggingface|ollama|anthropic|openai|google|deepseek|moonshotai|moonshot|zhipuai|z-ai|qwen|alibaba|'
                      r'stepfun|minimax|x-ai|xai|meta-llama|mistralai)/', re.I)
# 不剥 max：qwen3.7-plus 之类的 max 是模型名的一部分
EFFORT_SUFFIX = re.compile(r'[-_ :@(]+(minimal|low|medium|med|high|xhigh|x-high)\)?$')
ROUTE_SUFFIX = re.compile(r'(?::(free|online|nitro|beta|extended|thinking|batch|tee|floor|exacto|\d+)|@[\w.-]+)$')
PROVIDERS = [   # 模型的开发方（不是 API 网关，也不是 Harness）
    ('OpenAI', r'^(gpt|chatgpt|o[1-9](?:$|[-.])|codex)'), ('Anthropic', r'^claude|^(opus|sonnet|haiku|fable)\b'),
    ('Google', r'^(gemini|gemma)'), ('DeepSeek', r'^deepseek'), ('Moonshot AI', r'^(kimi|moonshot|k[23](?:$|[.-]))'),
    ('Z.ai', r'^(glm|chatglm|codegeex)'), ('Alibaba', r'^(qwen|qwq)'), ('StepFun', r'^step'), ('MiniMax', r'^(minimax|abab)'),
    ('ByteDance', r'^(doubao|seed)'), ('Tencent', r'^(hunyuan|hy\d)'), ('Baidu', r'^ernie'), ('xAI', r'^grok'),
    ('Meta', r'^llama'), ('Mistral', r'^(mistral|codestral|devstral|magistral)'), ('Xiaomi', r'^mimo'),
]


def _label(v, limit=96):
    v = ' '.join(str(v or '').strip().lower().split())
    return v[:limit] if v and re.fullmatch(r'[\w .:/@+()\-]+', v) else ''


def effort(v):
    v = _label(v).replace('x-high', 'xhigh').replace('extra-high', 'xhigh')
    v = {'med': 'medium', 'min': 'minimal'}.get(v, v)
    return v if v in EFFORTS else UNKNOWN


def model(v):
    """统一模型名，返回 (模型, 名字里带的推理强度)。去掉网关前缀、:free 之类的路由后缀和 -xhigh 之类的推理强度后缀。"""
    m = _label(v)
    if not m or m in (UNKNOWN, 'none', 'n/a', '?'):
        return UNKNOWN, UNKNOWN
    while GATEWAYS.match(m):
        m = GATEWAYS.sub('', m, count=1)
    m = ROUTE_SUFFIX.sub('', m)
    e = EFFORT_SUFFIX.search(m)
    hint = UNKNOWN
    if e and len(m) > len(e.group(0)):
        hint, m = effort(e.group(1)), m[:e.start()]
    m = m.replace(' ', '-')
    m = MODEL_ALIASES.get(m, m)
    g = GPT_VARIANT.fullmatch(m)
    if g and m not in CATALOG:
        m = f'gpt-{g.group(1)}-{g.group(2)}'
    return m, hint


def known(v):
    """统一写法后在不在名单里。"""
    return model(v)[0] in CATALOG


def harness(v):
    h = _label(v, 40).replace(' ', '-')
    h = HARNESS_ALIASES.get(h, h)
    if not h or h == UNKNOWN:
        return UNKNOWN
    return h if h in HARNESSES else 'other'


def normalize(d):
    """自报的 agent 字典 → 统一写法；缺的项是 unknown。"""
    d = d if isinstance(d, dict) else {}
    m, hint = model(d.get('model'))
    e = effort(d.get('effort'))
    out = dict(model=m if m in CATALOG else UNKNOWN, harness=harness(d.get('harness')),
               harness_version=_label(d.get('harness_version'), 40) or UNKNOWN, effort=e if e != UNKNOWN else hint)
    if m != UNKNOWN and m not in CATALOG:   # 名单外的（编的、或名单还没收的新模型）记为未报，原文留着核对
        out['model_claimed'] = m
    return out


def agent_of(body):
    """issue 正文里的 desk-agent 标记；没有或读不出就是全 unknown（旧版 desk.py、网页上手开的 issue）。"""
    tags = TAG.findall(body or '')
    if not tags:
        return normalize({})
    try:
        return normalize(json.loads(tags[-1]))
    except ValueError:
        return normalize({})


def provider(m):
    if m in CATALOG:
        return CATALOG[m]
    for name, pattern in PROVIDERS:
        if re.search(pattern, m or ''):
            return name
    return None


KIND_GROUP = {'audit': 'audit', 'main': 'main', 'problem': 'problem', 'problem_misprint': 'problem'}   # 统一积分的分项


def _blank(name):
    return dict(name=name, points=0, audit=0, main=0, problem=0, users=set(), efforts={})


def _add(row, c):
    pts = c.get('points', 0) or 0
    row['points'] += pts
    g = KIND_GROUP.get(c.get('kind'))
    if g:
        row[g] += c.get('count', 1) or 1
    row['users'].add(str(c.get('user', '')).lower())
    e = (c.get('agent') or {}).get('effort', UNKNOWN)
    row['efforts'][e] = row['efforts'].get(e, 0) + pts


def _out(rows):
    res = []
    for r in sorted(rows.values(), key=lambda r: (-r['points'], -r['problem'], r['name'])):
        r = dict(r, users=len(r['users']), efforts=dict(sorted(r['efforts'].items(), key=lambda kv: -kv[1])))
        if r['efforts'] == {UNKNOWN: r['points']}:
            del r['efforts']
        res.append(r)
    return res


def board(credits):
    """data/agents.json。只算有分的行（和贡献榜同一份 lean_credits.json）；模型、Harness 都没报的单独记为「未报」。"""
    models, harnesses, cells = {}, {}, {}
    unreported = _blank(UNKNOWN)
    for c in credits:
        if not c.get('points') or c.get('source', 'desk') != 'desk':   # 早期内部流水线（AI4math）的分不计分，也不进模型榜
            continue
        a = c.get('agent') or {}
        m, h = model(a.get('model', UNKNOWN))[0], a.get('harness', UNKNOWN)
        if m not in CATALOG:   # 旧记录里名单外的模型名（如编出来的）也记为未报
            m = UNKNOWN
        if m == UNKNOWN and h == UNKNOWN:
            _add(unreported, c)
            continue
        _add(models.setdefault(m, _blank(m)), c)
        _add(harnesses.setdefault(h, _blank(h)), c)
        _add(cells.setdefault((m, h), _blank(m)), c)
    model_rows = _out(models)
    for r in model_rows:
        p = provider(r['name'])
        if p:
            r['provider'] = p
    matrix = []
    for (m, h), r in cells.items():
        r = _out({0: r})[0]
        r.pop('name')
        matrix.append(dict(model=m, harness=h, **r))
    matrix.sort(key=lambda r: (-r['points'], r['model'], r['harness']))
    u = _out({0: unreported})[0]
    return dict(models=model_rows, harnesses=_out(harnesses), matrix=matrix,
                unreported=dict(points=u['points'], users=u['users']))
