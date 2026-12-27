"""PCC v5.1 Proof-Carrying Certificate Faithfulness Audit SDK (Option A + Mandatory Repair Annotation).

Zero external dependencies (Python stdlib only), model-agnostic (Prompt + Deterministic Gates +
Parser + No-HITL Decision SDK; LLM invocation is handled by the caller/orchestrator).

Core components:
  1. Lean/TeX extraction:
       - `extract_lean_cone`, `extract_witness_cone`, `extract_lean_annotations`
       - `extract_sibling_claims` (Fix 1b: label + 1-line Lean signature preview)
       - `build_numbered_tex` (anti-truncation head + anchor + tail multi-window)
  2. 0-token deterministic gates:
       - G0: `detect_definitional_tautology` (`P <-> helper` unfolding detector)
       - G1: `static_scan_proof` / `static_scan_disproof` (Tier-S risk & structure cards)
       - G2_v3: `polarity_check_atom_map` (dual-polarity concession detector; 0-token DISPROOF auto-reject)
       - G3a/G3b/G3d/G3e: verified `.tex` reslicing, halo, standing-constraint scan, proof/ref follower,
         and independent multi-anchor recovery
       - Certificate validation: `validate_cert_schema`
  3. Dual-mode submission policy:
       - `mode='strict'` (default): requires submitter-supplied alignment certificate (`cert.json` or
         embedded `pcc_cert`) for 2:1 cost shifting; returns `REJECT_MISSING_CERT` at 0 platform tokens if absent.
       - `mode='fallback-proposer'`: returns `needs_proposer` + ready-to-send `proposer_prompt` for legacy
         submissions lacking a certificate.
  4. Deterministic G4 & No-HITL production router (`apply_nohitl_decision`):
       - Enforces Option A semantic entailment (L |= P) + substantive refutation (rejects TYPO_ONLY)
       - Filters pure Lean syntax boilerplate (`[DecidableEq]`, unreachable helper `if`-guards)
       - Enforces mandatory explicit `-- [REPAIR]` commenting (`CLEAN_EXACT` | `VALID_WITH_ANNOTATED_REPAIR` |
         `REJECT_UNANNOTATED_REPAIR` with `max_bounce_rounds=2` cap | `MISFORMALIZED`)
       - Requires N=2 independent consensus votes before auto-accepting any `VALID_REFUTATION`.

CLI usage (JSON output):
  python3 tools/pcc_v51.py preflight --meta <meta.json> --lean <claims.lean> [--cert <cert.json>] [--tex <paper.tex>] [--strict]
  python3 tools/pcc_v51.py proposer-prompt --cid A1.claim_1 --polarity PROOF|DISPROOF --paper 2501.00001 --version v1 --label "Theorem 1" --lean <claims.lean> --tex <paper.tex>
  python3 tools/pcc_v51.py judge-package --cid A1.claim_1 --polarity PROOF|DISPROOF --paper 2501.00001 --version v1 --label "Theorem 1" --lean <claims.lean> --tex <paper.tex> [--cert <cert.json>] [--mode strict|fallback-proposer]
  python3 tools/pcc_v51.py decide --polarity PROOF|DISPROOF --judge1 <j1.json> [--judge2 <j2.json>] [--bounce-round 0]
"""
import argparse
import json
import re
import sys
from pathlib import Path

ENGINE_VERSION = '5.1'

# =============================================================================
# 1. Lean Parsing, Dependency Cone, Witness Cone, Comments & Sibling Signatures
# =============================================================================

_TOP_DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|partial|unsafe)\s+)*'
    r'(?:def|theorem|lemma|structure|inductive|abbrev|class|instance|axiom|opaque|example|'
    r'open|variable|universe|namespace|end|section|import|set_option|attribute|notation|macro|syntax)\b'
)
_DECL_NAME_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped|partial|unsafe)\s+)*'
    r'(?:def|theorem|lemma|structure|inductive|abbrev|class|opaque)\s+([^\s:({\[=]+)'
)
_ENV_KEEP_RE = re.compile(
    r'^(?:import|open|variable|universe|namespace|end|section|set_option|attribute|instance|local\s+instance|scoped|notation|macro)\b'
)
_ATTACHED_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*theorem\s+(prove|refute)_(claim_\d+)\b'
)
_ANTICHEAT_RE = re.compile(r'\b(?:sorry|admit|axiom\s+|native_decide)\b')


def strip_comments(src: str) -> str:
    """Remove Lean line (`--`) and nested block (`/- ... -/`) comments."""
    out, i, depth = [], 0, 0
    n = len(src)
    while i < n:
        if src.startswith('/-', i):
            depth, i = depth + 1, i + 2
        elif depth and src.startswith('-/', i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return re.sub(r'\n{3,}', '\n\n', ''.join(out)).strip()


def _make_block(lines: list[str], start_line: int) -> dict:
    text = '\n'.join(lines).strip()
    head = lines[0].strip() if lines else ''
    m = _DECL_NAME_RE.match(head)
    raw_name = m.group(1).rstrip('.,;:') if m else ''
    short_name = raw_name.rsplit('.', 1)[-1] if raw_name else ''
    is_env = bool(_ENV_KEEP_RE.match(head))
    kind = 'other'
    if re.search(r'\b(?:theorem|lemma)\b', head):
        kind = 'thm'
    elif re.search(r'\b(?:def|abbrev|structure|inductive|class)\b', head):
        kind = 'def'
    elif is_env:
        kind = 'env'
    return {
        'name': raw_name,
        'short_name': short_name,
        'kind': kind,
        'is_env': is_env,
        'start': start_line,
        'text': text,
    }


def split_lean_blocks(src: str) -> list[dict]:
    lines = src.replace('\r\n', '\n').split('\n')
    blocks, cur, cur_start = [], [], 1
    for idx, line in enumerate(lines, 1):
        stripped = line.lstrip(' ')
        indent = len(line) - len(stripped)
        if stripped and indent <= 2 and _TOP_DECL_RE.match(stripped):
            if cur:
                blocks.append(_make_block(cur, cur_start))
            cur = [line]
            cur_start = idx
        else:
            if not cur:
                cur_start = idx
            cur.append(line)
    if cur:
        blocks.append(_make_block(cur, cur_start))
    return blocks


def extract_lean_cone(raw_lean: str, claim_name: str, *, include_attached: bool = False, max_chars: int = 18_000) -> dict:
    """Extract Unicode-aware dependency cone for `claim_name` without ever truncating the target."""
    clean = strip_comments(raw_lean)
    blocks = split_lean_blocks(clean)
    by_full, by_short = {}, {}
    for idx, b in enumerate(blocks):
        b['bidx'] = idx
        if b['name']:
            by_full[b['name']] = idx
            by_short.setdefault(b['short_name'], []).append(idx)

    target_idx = by_full.get(claim_name)
    if target_idx is None and claim_name in by_short:
        target_idx = by_short[claim_name][-1]

    attached_blocks = []
    polarity = 'STATEMENT_ONLY'
    for b in blocks:
        head = b['text'].split('\n', 1)[0].strip()
        m = _ATTACHED_RE.match(head)
        if m and m.group(2) == claim_name:
            attached_blocks.append(b)
            polarity = 'DISPROOF' if m.group(1) == 'refute' else 'PROOF'

    needed_idxs = set()
    if target_idx is not None:
        work = [target_idx]
        while work:
            bi = work.pop()
            if bi in needed_idxs:
                continue
            needed_idxs.add(bi)
            blk = blocks[bi]
            tokens = set(re.findall(r"[^\W\d][\w'.]*", blk['text'], re.UNICODE))
            for t in list(tokens):
                if '.' in t:
                    tokens.add(t.rsplit('.', 1)[-1])
            for t in tokens:
                if t.startswith(('prove_claim_', 'refute_claim_')):
                    continue
                cand_idxs = []
                if t in by_full:
                    cand_idxs.append(by_full[t])
                elif t in by_short:
                    for ci in by_short[t]:
                        if blocks[ci]['kind'] == 'def' or (ci < target_idx and len(by_short[t]) <= 2):
                            cand_idxs.append(ci)
                for ci in cand_idxs:
                    if ci not in needed_idxs and blocks[ci]['short_name'] != claim_name:
                        if blocks[ci]['kind'] == 'def' or len(blocks[ci]['text']) < 1200:
                            work.append(ci)

    kept_imports, kept_opens, kept_defs, seen_env = [], [], [], set()
    needed_names = {blocks[i]['short_name'] for i in needed_idxs if blocks[i]['short_name']}
    for b in blocks:
        if b['is_env']:
            head = b['text'].split('\n', 1)[0].strip()
            if head.startswith('import ') and head not in seen_env:
                seen_env.add(head)
                kept_imports.append(head)
            elif head.startswith(('open ', 'variable ', 'universe ')) and len(b['text']) < 200:
                if b['text'] not in seen_env and len(kept_opens) < 12:
                    seen_env.add(b['text'])
                    kept_opens.append(b['text'])
            elif re.match(r'^(?:local\s+|scoped\s+|noncomputable\s+)*instance\b', head) and len(b['text']) < 1500:
                toks = set(re.findall(r"[^\W\d][\w']*", b['text'], re.UNICODE))
                if toks & needed_names:
                    kept_defs.append((False, b['text']))
        elif b['bidx'] in needed_idxs:
            txt = re.sub(
                r'(#?\[)([0-9a-fA-FxXbB_,\s()+-]{1800,})(\])',
                lambda m: f'{m.group(1)}{m.group(2)[:120]} ... ({len(m.group(2))} chars) ... {m.group(2)[-80:]}{m.group(3)}',
                b['text'],
            )
            kept_defs.append((b['bidx'] == target_idx, txt))

    header_str = '\n'.join(kept_imports + kept_opens)
    target_txt = '\n\n'.join(t for is_t, t in kept_defs if is_t)
    helper_txts = [t for is_t, t in kept_defs if not is_t]
    budget = max(2500, max_chars - len(header_str) - len(target_txt) - 200)
    kept_helpers, used = [], 0
    for ht in reversed(helper_txts):
        if used + len(ht) + 2 <= budget:
            kept_helpers.append(ht)
            used += len(ht) + 2
    kept_helpers.reverse()
    omitted = len(helper_txts) - len(kept_helpers)
    parts = [p for p in [header_str] + kept_helpers + ([f'/- ... {omitted} distant helper defs omitted ... -/'] if omitted else []) + [target_txt] if p]
    stmt_code = '\n\n'.join(parts)

    proof_excerpt = ''
    if attached_blocks:
        plines = attached_blocks[0]['text'].splitlines()
        proof_excerpt = '\n'.join(plines[:45])
        if len(plines) > 45:
            proof_excerpt += f'\n  -- ... ({len(plines) - 45} more lines omitted)'
    if include_attached and proof_excerpt:
        stmt_code = stmt_code + '\n\n' + proof_excerpt

    return {
        'stmt_code': stmt_code,
        'polarity': polarity,
        'proof_excerpt': proof_excerpt,
        'num_deps': len(needed_idxs),
    }


def _extract_sub_forensics(sub_text: str) -> dict:
    clean = strip_comments(sub_text)
    m_pol = re.search(r'theorem\s+solution\s*:\s*([^\n:=]+)', clean)
    sig = m_pol.group(1).strip() if m_pol else ''
    polarity = 'DISPROOF' if (sig.startswith('¬') or '¬ ' in sig[:12] or 'Not ' in sig[:12]) else 'PROOF'
    lines = clean.splitlines()
    idx = next((i for i, l in enumerate(lines) if re.match(r'\s*theorem\s+solution\b', l)), 0)
    excerpt = '\n'.join(lines[idx:idx + 55])
    if len(lines) - idx > 55:
        excerpt += f'\n  -- ... ({len(lines) - idx - 55} more lines omitted)'
    return {'polarity': polarity, 'proof_excerpt': excerpt}


def extract_witness_cone(raw_lean: str, claim_name: str, sub_text: str = '', max_chars: int = 8_500) -> dict:
    """Extract attached `refute_claim_k` / external `theorem solution` plus 2-hop witness helper defs."""
    clean = strip_comments(raw_lean)
    blocks = split_lean_blocks(clean)
    by_full, by_short = {}, {}
    for idx, b in enumerate(blocks):
        b['bidx'] = idx
        if b['name']:
            by_full[b['name']] = idx
            by_short.setdefault(b['short_name'], []).append(idx)

    stmt_cone = extract_lean_cone(raw_lean, claim_name, include_attached=False)
    stmt_text = stmt_cone['stmt_code']
    polarity = stmt_cone['polarity']

    att_blk = None
    for b in blocks:
        head = b['text'].split('\n', 1)[0].strip()
        m = _ATTACHED_RE.match(head)
        if m and m.group(2) == claim_name:
            att_blk = b
            break

    witness_defs, proof_body = [], ''
    if att_blk is not None:
        plines = att_blk['text'].splitlines()
        proof_body = '\n'.join(plines[:65])
        if len(plines) > 65:
            proof_body += f'\n  -- ... ({len(plines) - 65} more lines omitted)'
        seen = {att_blk['bidx']}
        frontier = [att_blk['bidx']]
        for _ in range(2):
            nxt = []
            for bi in frontier:
                toks = set(re.findall(r"[^\W\d][\w'.]*", blocks[bi]['text'], re.UNICODE))
                for t in list(toks):
                    if '.' in t:
                        toks.add(t.rsplit('.', 1)[-1])
                for t in toks:
                    if t == claim_name or t.startswith(('prove_claim_', 'refute_claim_')):
                        continue
                    cands = []
                    if t in by_full:
                        cands.append(by_full[t])
                    elif t in by_short:
                        for ci in by_short[t]:
                            if ci < att_blk['bidx'] and len(by_short[t]) <= 2:
                                cands.append(ci)
                    for ci in cands:
                        if ci not in seen:
                            seen.add(ci)
                            blk = blocks[ci]
                            head_sig = blk['text'].split('\n', 1)[0].strip()
                            if head_sig and head_sig in stmt_text:
                                continue
                            if (blk['kind'] == 'def' and len(blk['text']) < 2200) or (
                                blk['kind'] == 'thm' and len(blk['text']) < 900
                            ):
                                witness_defs.append(blk)
                                nxt.append(ci)
            frontier = nxt
        witness_defs.sort(key=lambda b: b['bidx'])
    elif sub_text:
        sf = _extract_sub_forensics(sub_text)
        polarity = sf['polarity']
        proof_body = sf['proof_excerpt']

    parts, used = [], len(proof_body) + 100
    for wd in witness_defs:
        txt = wd['text']
        if used + len(txt) + 2 <= max_chars:
            parts.append(txt)
            used += len(txt) + 2
    helper_str = '\n\n'.join(parts)
    full_witness = (
        (f'-- Witness helper definitions used by refutation:\n{helper_str}\n\n' if helper_str else '')
        + f'-- Refutation proof:\n{proof_body or "(none)"}'
    )
    return {'polarity': polarity, 'witness_code': full_witness, 'num_witness_helpers': len(parts)}


def extract_lean_annotations(raw_lean: str, claim_name: str) -> str:
    """Extract Lean docstrings (`/-- ... -/`) and comments (`-- ...`) near `claim_name` or marked as repairs."""
    lines = raw_lean.splitlines()
    target_idx = -1
    for i, ln in enumerate(lines):
        if re.search(rf'\b(def|theorem|abbrev|lemma)\s+{re.escape(claim_name)}\b', ln):
            target_idx = i
            break

    ann_lines, in_block = [], False
    marker_re = re.compile(r'REPAIR|GUARD|TYPO|NOTE|IMPLICIT|STRONGER|GENERALI|修正|补|注|约定|笔误|非退化', re.I)
    for i, ln in enumerate(lines):
        st = ln.strip()
        if '/--' in st or '/-' in st:
            in_block = True
        is_near = (target_idx == -1) or (abs(i - target_idx) <= 45)
        has_marker = bool(marker_re.search(ln))
        if in_block or st.startswith('--') or ('--' in ln and is_near) or has_marker:
            if is_near or has_marker or i < 35:
                ann_lines.append(f'Lean L{i + 1}: {ln[:220]}')
        if '-/' in st:
            in_block = False

    if not ann_lines:
        return '(NO comments or repair annotations found anywhere near `claim_k` in the submitted `.lean` file!)'
    return '\n'.join(ann_lines[:45])


def _extract_claim_signatures(raw_lean: str, max_sig_chars: int = 165) -> dict[str, str]:
    """Fix 1b: Extract compact 1-line Lean signature preview for every `def/theorem claim_N`."""
    sigs: dict[str, str] = {}
    pattern = re.compile(
        r'^(?:noncomputable\s+|private\s+|protected\s+)?(?:def|theorem|abbrev)\s+(claim_\d+)\b(.*?)'
        r'(?=\n(?:noncomputable\s+|private\s+|protected\s+)?(?:def|theorem|lemma|abbrev|structure|class|inductive|end|section|namespace)\b|\Z)',
        re.M | re.S,
    )
    for m in pattern.finditer(raw_lean):
        cname = m.group(1)
        if cname in sigs:
            continue
        raw_body = m.group(2)
        if ':= by' in raw_body:
            raw_body = raw_body.split(':= by', 1)[0]
        raw_body = re.sub(r'^\s*:\s*Prop\s*:=\s*', '', raw_body)
        compact = re.sub(r'\s+', ' ', raw_body).strip()
        if len(compact) > max_sig_chars:
            compact = compact[:max_sig_chars - 3].rstrip() + '...'
        sigs[cname] = compact
    return sigs


def extract_sibling_claims(raw_lean: str, cid: str, all_claims_index: dict | None = None) -> str:
    """Fix 1 + Fix 1b: Extract sibling `claim_*` labels AND 1-line Lean signatures (0-token scope boundary)."""
    form = cid.split('.')[0] if '.' in cid else 'A0'
    sigs = _extract_claim_signatures(raw_lean, max_sig_chars=165)
    entries: list[tuple[int, str]] = []

    def _cnum(name: str) -> int:
        m = re.search(r'claim_(\d+)', name)
        return int(m.group(1)) if m else 9999

    seen_cnames: set[str] = set()
    if all_claims_index:
        for k, v in sorted(all_claims_index.items()):
            if k.startswith(form + '.') and k != cid:
                cname = k.split('.', 1)[1]
                seen_cnames.add(cname)
                lbl = v.get('label', '(unlabeled)') if isinstance(v, dict) else str(v)
                sig = sigs.get(cname, '')
                line = f'- {k} [{lbl}]: `{sig}`' if sig else f'- {k}: {lbl}'
                entries.append((_cnum(cname), line))

    for cname, sig in sigs.items():
        full_k = f'{form}.{cname}'
        if full_k != cid and cname not in seen_cnames:
            entries.append((_cnum(cname), f'- {full_k} [same .lean file]: `{sig}`'))

    if not entries:
        return '(Single-claim submission; no sibling claims in this file.)'
    if len(entries) > 20:
        tnum = _cnum(cid)
        entries = sorted(entries, key=lambda pair: (abs(pair[0] - tnum), pair[0]))[:18]
    entries = sorted(entries, key=lambda pair: pair[0])
    return '\n'.join(line for _, line in entries)


# =============================================================================
# 2. 0-Token Gates: G0 Tautology, G1 Static Scanners, G2_v3 Polarity, G3a-G3e
# =============================================================================

def detect_definitional_tautology(stmt_code: str, claim_name: str) -> list[str]:
    """只提示整个等价式疑似展开同一个谓词的情况。静态匹配不能代替 Lean 校验。"""
    blocks = split_lean_blocks(strip_comments(stmt_code))
    claim = next((b['text'] for b in blocks if b['short_name'] == claim_name), '')
    body = claim.partition(':=')[2].strip()
    if body.count('↔') != 1:
        return []

    # 只处理简单的外层全称量词。遇到嵌套表达式宁可交给语义审核。
    body = re.sub(r'^∀\s+[\w\s\'():→]+,\s*', '', body)
    left, right = (part.strip() for part in body.split('↔'))

    def normalized(expr):
        # 允许单个全称绑定变量改名，例如 ∀ x : Nat, ... 与 ∀ y : Nat, ...
        expr = expr.strip()
        if expr.startswith('(') and expr.endswith(')') and '(' not in expr[1:-1]:
            expr = expr[1:-1].strip()
        tokens = re.findall(r"[\w']+|[^\s]", expr)
        if len(tokens) > 3 and tokens[0] == '∀' and tokens[2] in (':', ','):
            name = tokens[1]
            tokens = [None if t == name else t for t in tokens]
        return tokens

    for block in blocks:
        name = block['short_name']
        if not name or name == claim_name or block['kind'] != 'def':
            continue
        head, _, definition = block['text'].partition(':=')
        if not definition.strip() or not re.search(r':\s*Prop\s*$', head):
            continue
        params = re.findall(r"\(([\w']+)\s*:", head)
        for call, other in ((left, right), (right, left)):
            if call.split() != [name, *params]:
                continue
            if normalized(definition) == normalized(other):
                return [f'[G0_DEF_UNFOLDING_TAUTOLOGY] `{claim_name}` may unfold `{name}`. '
                        'Check the arguments and both sides against the paper before deciding.']
    return []


_ENV_MAP = {
    'theorem': r'(?:theorem|thm|theo)',
    'thm': r'(?:theorem|thm|theo)',
    'lemma': r'(?:lemma|lem)',
    'lem': r'(?:lemma|lem)',
    'proposition': r'(?:proposition|prop)',
    'prop': r'(?:proposition|prop)',
    'corollary': r'(?:corollary|cor)',
    'cor': r'(?:corollary|cor)',
    'remark': r'(?:remark|rem|rmk)',
    'example': r'(?:example|ex|exa|exmp)',
    'fact': r'(?:fact)',
    'table': r'(?:table)',
    'definition': r'(?:definition|defn|def)',
    'conjecture': r'(?:conjecture|conj)',
}


def _norm_ws(s: str) -> str:
    return re.sub(r'\s+', '', s or '')


def _find_independent_anchors(tex_lines: list[str], label: str) -> list[tuple[int, str]]:
    """G3e: 0-token deterministic LaTeX anchor locator using structural identifiers from `label`."""
    n = len(tex_lines)
    hits: list[tuple[int, int, str]] = []
    lbl = label or ''

    sec_m = re.search(r'(?:§|Section|Sec\.?)\s*(\d+)', lbl, re.I)
    if sec_m:
        sec_num = int(sec_m.group(1))
        sec_lines = [i + 1 for i, l in enumerate(tex_lines) if re.match(r'\s*\\section\*?\{', l)]
        if 1 <= sec_num <= len(sec_lines):
            hits.append((85, sec_lines[sec_num - 1], f'Section {sec_num}'))

    eq_m = re.search(r'(?:Equation|Eq\.?)\s*\(?([0-9]+(?:\.[0-9]+)?)\)?|\(([0-9]+\.[0-9]+)\)', lbl, re.I)
    if eq_m:
        eq_id = eq_m.group(1) or eq_m.group(2)
        esc = re.escape(eq_id)
        for i, l in enumerate(tex_lines, 1):
            if re.search(rf'\\label\{{[^}}]*{esc}[^}}]*\}}|\\tag\{{{esc}\}}', l):
                hits.append((95, i, f'Eq ({eq_id})'))
                break

    env_m = re.search(
        r'\b(Theorem|Thm|Lemma|Lem|Proposition|Prop|Corollary|Cor|Remark|Example|Fact|Table|Definition|Conjecture)\s*\.?\s*([0-9]+(?:\.[0-9]+)?)',
        lbl,
        re.I,
    )
    if env_m:
        ekey, enum = env_m.group(1).lower(), env_m.group(2)
        epat = _ENV_MAP.get(ekey, re.escape(ekey))
        num_tail = enum.split('.')[-1]
        env_starts = [i + 1 for i, l in enumerate(tex_lines) if re.search(rf'\\begin\{{{epat}\*?\}}', l, re.I)]
        esc_full, esc_dotless = re.escape(enum), re.escape(enum.replace('.', ''))
        direct = None
        for ln in env_starts:
            win = '\n'.join(tex_lines[ln - 1:min(n, ln + 4)])
            if re.search(rf'\\label\{{[^}}]*(?:{esc_full}|{esc_dotless})[^}}]*\}}|\[\s*[^\]]*{esc_full}[^\]]*\]', win, re.I):
                direct = ln
                break
        if direct:
            hits.append((100, direct, f'{env_m.group(1)} {enum} (label match)'))
        elif enum.isdigit() and 1 <= int(enum) <= len(env_starts):
            hits.append((75, env_starts[int(enum) - 1], f'{env_m.group(1)} #{enum} (ordinal)'))
        elif '.' in enum:
            sec_idx = int(enum.split('.')[0])
            sec_lines = [i + 1 for i, l in enumerate(tex_lines) if re.match(r'\s*\\section\*?\{', l)]
            if 1 <= sec_idx <= len(sec_lines):
                s_lo = sec_lines[sec_idx - 1]
                s_hi = sec_lines[sec_idx] if sec_idx < len(sec_lines) else n
                sec_envs = [ln for ln in env_starts if s_lo <= ln < s_hi]
                k_ord = int(num_tail)
                if 1 <= k_ord <= len(sec_envs):
                    hits.append((80, sec_envs[k_ord - 1], f'{env_m.group(1)} {enum} (section ordinal)'))

    en_words = [
        w for w in re.findall(r'[A-Za-z]{4,}', lbl)
        if w.lower() not in {
            'theorem', 'lemma', 'proposition', 'corollary', 'remark', 'example', 'proof', 'step',
            'claim', 'section', 'equation', 'table', 'fact', 'printed', 'literal', 'case', 'with', 'from', 'that', 'this',
        }
    ]
    if len(en_words) >= 2:
        best_ln, best_c = None, 0
        for i, l in enumerate(tex_lines, 1):
            if l.strip().startswith('%'):
                continue
            low = l.lower()
            c = sum(1 for w in set(en_words[:6]) if w.lower() in low)
            if c > best_c:
                best_c, best_ln = c, i
        if best_ln and best_c >= 2:
            hits.append((60 + 10 * best_c, best_ln, f'phrase match ({best_c} words)'))

    hits.sort(key=lambda x: -x[0])
    out = []
    for sc, ln, why in hits:
        if all(abs(ln - prev_ln) > 35 for prev_ln, _ in out):
            out.append((ln, f'{why} [score={sc}]'))
        if len(out) >= 2:
            break
    return out


def build_numbered_tex(raw_tex: str, label: str = '', max_chars: int = 195_000) -> str:
    """Anti-truncation 1-based numbered `.tex` builder for Proposer prompts."""
    lines = raw_tex.splitlines()
    numbered, in_skip = [], False
    for i, ln in enumerate(lines, 1):
        st = ln.strip()
        if not st.startswith('%') and re.search(r'\\begin\{(thebibliography|tikzpicture|pgfpicture)\}', ln):
            in_skip = True
        if not in_skip and st and not st.startswith('%'):
            numbered.append((i, f'L{i}: {ln}'))
        if not st.startswith('%') and re.search(r'\\end\{(thebibliography|tikzpicture|pgfpicture)\}', ln):
            in_skip = False
    full = '\n'.join(x[1] for x in numbered)
    if len(full) <= max_chars:
        return full

    anchors = _find_independent_anchors(lines, label)
    keep_idx, acc = set(), 0
    for idx, (_, txt) in enumerate(numbered):
        keep_idx.add(idx)
        acc += len(txt) + 1
        if acc >= 55_000:
            break
    for aln, _ in anchors:
        if not numbered:
            break
        center = min(range(len(numbered)), key=lambda k: abs(numbered[k][0] - aln))
        acc_a = 0
        for d in range(len(numbered)):
            added = False
            for j in (center - d, center + d):
                if 0 <= j < len(numbered) and j not in keep_idx:
                    keep_idx.add(j)
                    acc_a += len(numbered[j][1]) + 1
                    added = True
            if acc_a >= 75_000 or not added:
                break
    acc_t = 0
    for idx in range(len(numbered) - 1, -1, -1):
        if idx not in keep_idx:
            keep_idx.add(idx)
            acc_t += len(numbered[idx][1]) + 1
            if acc_t >= 35_000:
                break
    out_lines, prev = [], -1
    for idx in sorted(keep_idx):
        if prev != -1 and idx > prev + 1:
            out_lines.append('% [... middle section omitted ...]')
        out_lines.append(numbered[idx][1])
        prev = idx
    return '\n'.join(out_lines)[:max_chars]


def _extract_proof_after(tex_lines: list[str], start_after_line: int, max_lines: int = 90) -> tuple[int, int] | None:
    n = len(tex_lines)
    p_start = None
    for ln in range(start_after_line + 1, min(n, start_after_line + 25) + 1):
        s = tex_lines[ln - 1]
        if re.search(r'\\begin\{proof\}|\\pf\b|\\proof\b|\{\\bf\s*Proof|\bProof\s*[\.:]|\\textbf\{Proof', s):
            p_start = ln
            break
        if re.search(r'\\begin\{(?:theorem|thm|proposition|prop|lemma|lem|corollary|cor)\}|\\section\*?\{', s):
            break
    if p_start is None:
        return None
    p_end = min(n, p_start + max_lines - 1)
    for ln in range(p_start, min(n, p_start + max_lines) + 1):
        if re.search(r'\\end\{proof\}|\\endproof\b|\\hfill\\Box|\\qed\b', tex_lines[ln - 1]):
            p_end = ln
            break
    return (p_start, p_end)


def _find_label_refs_and_appendix_proofs(tex_lines: list[str], ts: int, te: int, covered: set[int]) -> list[str]:
    """G3d: Auto-follow immediate proof, restated/appendix proofs, referenced labels, and preceding subsection proof."""
    n = len(tex_lines)
    blocks = []
    target_txt = '\n'.join(tex_lines[max(0, ts - 1):min(n, te)])
    near_txt = '\n'.join(tex_lines[max(0, ts - 1):min(n, te + 10)])

    imm = _extract_proof_after(tex_lines, te, max_lines=95)
    if imm:
        lo, hi = imm
        new_lns = [ln for ln in range(lo, hi + 1) if ln not in covered]
        if len(new_lns) >= 3:
            chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)
            blocks.append(f'--- [PLATFORM G3d AUTO-PROOF IMMEDIATELY AFTER TARGET | OFFICIAL .tex L{lo}-L{hi}] ---\n{chunk[:5500]}')
            covered.update(new_lns)

    own_labels = re.findall(r'\\(?:my)?label\{([^}]+)\}', target_txt)
    for lbl in own_labels[:3]:
        esc = re.escape(lbl)
        for idx, line in enumerate(tex_lines, 1):
            if ts - 5 <= idx <= te + 5:
                continue
            if re.search(rf'\\(?:auto|eq|c)?ref\{{{esc}\}}', line) and re.search(
                r'proof|restat|appendix|section|subsection|thm|theorem', line, re.I
            ):
                win_lo = max(1, idx - 4)
                win_hi = min(n, idx + 85)
                for ln in range(idx + 1, win_hi + 1):
                    if re.search(r'\\end\{proof\}|\\endproof\b', tex_lines[ln - 1]):
                        win_hi = ln
                        break
                new_lns = [ln for ln in range(win_lo, win_hi + 1) if ln not in covered]
                if len(new_lns) >= 3:
                    chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)
                    blocks.append(f'--- [PLATFORM G3d AUTO-FOLLOWED PROOF FOR \\label{{{lbl}}} | OFFICIAL .tex L{win_lo}-L{win_hi}] ---\n{chunk[:6500]}')
                    covered.update(new_lns)
                    break

    app_refs = re.findall(r'Proof[^\n]{0,40}\\(?:auto|c)?ref\{([^}]+)\}', near_txt, re.I)
    for aref in app_refs[:2]:
        esc = re.escape(aref)
        for idx, line in enumerate(tex_lines, 1):
            if re.search(rf'\\(?:my)?label\{{{esc}\}}', line):
                win_lo, win_hi = max(1, idx - 2), min(n, idx + 110)
                new_lns = [ln for ln in range(win_lo, win_hi + 1) if ln not in covered]
                if len(new_lns) >= 3:
                    chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)
                    blocks.append(f'--- [PLATFORM G3d AUTO-FOLLOWED APPENDIX PROOF \\label{{{aref}}} | OFFICIAL .tex L{win_lo}-L{win_hi}] ---\n{chunk[:6500]}')
                    covered.update(new_lns)
                    break

    in_refs = re.findall(r'\\(?:auto|eq|c)?ref\{([^}]+)\}', target_txt)
    ref_budget = 3500
    for rlbl in dict.fromkeys(in_refs):
        if rlbl in own_labels or ref_budget <= 0:
            continue
        esc = re.escape(rlbl)
        for idx, line in enumerate(tex_lines, 1):
            if re.search(rf'\\(?:my)?label\{{{esc}\}}', line):
                win_lo, win_hi = max(1, idx - 3), min(n, idx + 18)
                new_lns = [ln for ln in range(win_lo, win_hi + 1) if ln not in covered]
                if new_lns:
                    chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)[:1600]
                    blocks.append(f'--- [PLATFORM G3d AUTO-FOLLOWED REF \\label{{{rlbl}}} | OFFICIAL .tex L{win_lo}-L{win_hi}] ---\n{chunk}')
                    covered.update(new_lns)
                    ref_budget -= len(chunk)
                break

    if not imm and ts > 40:
        pre_lo = max(1, ts - 65)
        if any(re.search(r'\\end\{proof\}|\\begin\{proof\}', tex_lines[ln - 1]) for ln in range(pre_lo, ts)):
            new_lns = [ln for ln in range(pre_lo, ts) if ln not in covered and tex_lines[ln - 1].strip() and not tex_lines[ln - 1].strip().startswith('%')]
            if new_lns:
                chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)[:4500]
                blocks.append(f'--- [PLATFORM G3d PRECEDING SUBSECTION PROOF CONTEXT | OFFICIAL .tex L{pre_lo}-L{ts - 1}] ---\n{chunk}')
                covered.update(new_lns)

    return blocks


def _static_risk_scan_base(stmt_code: str) -> list[str]:
    import desk_scope
    warnings = []
    if desk_scope.ambiguous(stmt_code):
        warnings.append('[IFF_PRECEDENCE] Lean reads H → P ↔ Q as (H → P) ↔ Q. '
                        'Check the intended scope of all assumptions. If H guards both directions, '
                        'the intended statement is H → (P ↔ Q). Check every witness against H.')
    nat_vars = set(re.findall(r"(?<![\w'])([A-Za-z_][\w']*)\s*:\s*(?:ℕ|Nat)(?!\w)", stmt_code))
    for m in re.finditer(r"\(\s*([A-Za-z_][\w'\s]*)\s*:\s*(?:ℕ|Nat)\s*\)", stmt_code):
        nat_vars.update(m.group(1).split())
    for v in sorted(nat_vars):
        word = rf"(?<![\w']){re.escape(v)}(?![\w'])"
        if re.search(rf'\^\s*\(\s*{word}\s*-\s*[1-9]\d*\s*\)', stmt_code):
            pos = rf'(?:0\s*<\s*{word}|{word}\s*>\s*0|1\s*≤\s*{word}|{word}\s*≥\s*1|{word}\s*≠\s*0|\b(?:Pos|NeZero)\s+{word})'
            if not re.search(pos, stmt_code):
                warnings.append(f'[PREFLIGHT_NAT_POW_SUB] `{v} : ℕ` subtracted in exponent without positivity guard ({v}=0 truncates to ^0=1).')
    if re.search(r'/\s*\(?\s*Real\.log\b', stmt_code):
        warnings.append('[PREFLIGHT_LOG_DENOM] `Real.log` in denominator — check if argument can equal 1 (log 1 = 0 -> x/0 = 0).')
    if re.search(r"(?:∏'|\btprod\b)", stmt_code) and 'Multipliable' not in stmt_code:
        warnings.append("[PREFLIGHT_TPROD] Infinite product `∏'`/`tprod` without `Multipliable` guard (defaults to 1).")
    if re.search(r'(?:∫|MeasureTheory\.integral)', stmt_code) and not re.search(r'\bIntegrable\b', stmt_code):
        warnings.append('[INTEGRAL_NO_INTEGRABLE] Bochner integral `∫` without `Integrable` guard (non-integrable functions default to 0!).')
    if re.search(r'\b(?:sInf|iInf|sSup|iSup)\b', stmt_code):
        warnings.append('[SINF_SSUP_EMPTY] Uses `sInf`/`iInf`/`sSup`/`iSup` — verify set is nonempty & bounded (empty set defaults to 0!).')
    if re.search(r'\b(?:Real\.Gamma|Complex\.Gamma)\b', stmt_code):
        warnings.append('[GAMMA_POLE] Uses `Gamma` — evaluates to 0 at non-positive integers in Mathlib.')
    if re.search(r'\bFin\s+[2-9]\d*\b', stmt_code) and not re.search(r'\bFin\s+[23]\b', stmt_code):
        fins = sorted(set(re.findall(r'\bFin\s+\d+\b', stmt_code)))
        warnings.append(f'[HARDCODED_FIN] Hardcoded finite dimensions {fins[:4]} — verify paper states a concrete instance rather than general n.')
    if re.search(r'\b(?:SimpleGraph|Adj)\b', stmt_code) and not re.search(r'\bConnected\b', stmt_code):
        warnings.append('[GRAPH_NO_CONNECTED] Uses `SimpleGraph` without `.Connected` — verify if paper assumes graph is connected.')
    if re.search(r'\bReal\.log\b', stmt_code) and not re.search(r'\bReal\.logb\b', stmt_code):
        warnings.append('[LOG_BASE] Uses `Real.log` (base e) — verify paper logarithm base convention (e vs 2 vs 10).')
    if re.search(r'(?:Equiv\.swap|Equiv\.Perm|\.trans\b)', stmt_code) and '.trans' in stmt_code:
        warnings.append('[MATHLIB_EQUIV_TRANS] Uses `Equiv.trans` — verify composition order.')
    return warnings


def _extract_claim_binders_and_guards(stmt_code: str, claim_name: str) -> dict:
    m = re.search(rf'(?:noncomputable\s+)?def\s+{re.escape(claim_name)}\b(.*)', stmt_code, re.S)
    cbody = m.group(1) if m else stmt_code
    u_vars = []
    for bm in re.finditer(r'∀\s*\(([^()]{1,120})\)', cbody):
        u_vars.append(bm.group(1).strip())
    for bm in re.finditer(r"∀\s*([a-zA-Z0-9_'\s]+:\s*[A-Za-z0-9_.\sℕℤℝℂℚ]+?)(?=[,\n])", cbody):
        s = bm.group(1).strip()
        if s not in u_vars:
            u_vars.append(s)

    unguarded_nat = []
    for vblock in u_vars:
        if re.search(r':\s*(?:ℕ|Nat)\b', vblock):
            names = [w for w in vblock.split(':')[0].split() if re.match(r"^[a-zA-Z_][a-zA-Z0-9_']*$", w)]
            for nm in names:
                if not re.search(rf'(?:0\s*<\s*{re.escape(nm)}\b|{re.escape(nm)}\s*>\s*0\b|[1-9]\s*≤\s*{re.escape(nm)}\b|{re.escape(nm)}\s*≥\s*[1-9]\b|{re.escape(nm)}\s*≠\s*0\b)', cbody):
                    unguarded_nat.append(nm)

    helper_traps = []
    for dm in re.finditer(
        r"(?m)^(?:noncomputable\s+)?(?:def|abbrev)\s+([A-Za-z0-9_']+)\b(.*?)(?=\n(?:(?:noncomputable\s+|private\s+)?(?:def|abbrev|theorem|lemma|structure|end)\b)|\Z)",
        stmt_code,
        re.S,
    ):
        dname, body = dm.group(1), dm.group(2)
        if dname == claim_name:
            continue
        tags = []
        if re.search(r'(?:¬\s*∀|∀\s)', body):
            tags.append('internal_∀')
        if re.search(r'↥|Subtype', body):
            tags.append('subtype_↥')
        if re.search(r'\bsSup\b|\bsInf\b', body):
            tags.append('sSup/sInf')
        if '↔' in body:
            tags.append('bicond_↔')
        if tags:
            helper_traps.append(f'{dname}[{",".join(tags)}]')
    return {'universal_binders': u_vars[:8], 'unguarded_nat_vars': unguarded_nat[:8], 'helper_traps': helper_traps[:8]}


def _extract_concrete_witness_card(witness_code: str) -> list[str]:
    extracted = []
    for ln in witness_code.splitlines():
        s = ln.strip()
        if not s or s.startswith('--'):
            continue
        if re.match(r'^(?:private\s+|noncomputable\s+)?(?:def|abbrev|let)\s+\w+', s):
            extracted.append(s[:160])
        elif re.search(r'\b(?:use|refine\s*⟨|exact\s*⟨|specialize\s+h|have\s+\w+\s*:=\s*h\b)\b', s):
            extracted.append(s[:160])
        elif re.search(r'\bh\s+(?:0|1|2|3|4|5|\(-|\(|⟨|\[|Fin\s+[0-4]|fun\s)', s):
            extracted.append(s[:160])
        if len(extracted) >= 14:
            break
    return extracted


def static_scan_disproof(stmt_code: str, witness_code: str) -> tuple[list[str], list[str]]:
    """0-token Tier-S static scanner for DISPROOF submissions."""
    risks = _static_risk_scan_base(stmt_code)
    recency = []

    if re.search(r'\b(?:IsClosed|IsOpen|IsCompact|Continuous|ContinuousOn|LowerSemicontinuous)\b', stmt_code) and re.search(r'↥|Subtype|\bContinuousOn\b|\.val\b', stmt_code):
        risks.append('[SUBSPACE_TOPOLOGY_TRAP] Topological predicate on subtype `↥(...)` or relative domain — verify ambient vs subspace topology in proof!')
        recency.append('S1-TOPOLOGY: Check `IsClosed`/`IsCompact`/`Continuous` on subtype `↥(...)` vs AMBIENT space in proof.')

    aux_q_defs = []
    for m in re.finditer(
        r"(?m)^(?:noncomputable\s+)?def\s+([A-Za-z0-9_']+)\b(.*?)(?=\n(?:(?:noncomputable\s+|private\s+)?(?:def|theorem|lemma|structure|abbrev|end)\b)|\Z)",
        stmt_code,
        re.S,
    ):
        if not re.match(r'^claim_\d+$', m.group(1)) and re.search(r'(?:¬\s*∀|∀\s*[({]?[a-zA-Z0-9_\s:]+,)', m.group(2)):
            aux_q_defs.append(m.group(1))
    if aux_q_defs:
        risks.append(f'[AUX_PREDICATE_QUANTIFIER_TRAP] Helper predicate(s) `{", ".join(aux_q_defs[:5])}` contain internal `∀`/`¬∀` — verify domain scope!')
        recency.append('S1-QUANTIFIER: Helper `def` has internal `∀`/`¬∀` — check if paper restricts it to a standing subspace/family.')

    if re.search(r'≤\s*[A-Z]\b', stmt_code) and re.search(r'\(-[a-zA-Z0-9_.\(]', stmt_code) and not re.search(r'\|[^|]+\|\s*≤\s*[A-Z]\b', stmt_code):
        risks.append('[ONE_SIDED_BOUND_TRAP] One-sided bound `≤ M` alongside negative entries without `|·| ≤ M`.')
        recency.append('S3-BOUND: One-sided `≤ M` without `|·|` alongside negative terms.')

    if re.search(r'\b0\s+0\s+0\b|\[\s*\]|List\.nil|∅|\bFin\s+0\b|\bFin\s+1\b|:=\s*0\b|\bh\s+0\s+0\b', witness_code):
        risks.append('[S3_ZERO_OR_EMPTY_WITNESS] Witness uses zero, empty, or minimal-size boundary values — check standing positivity/non-degeneracy.')
        recency.append('S3-DEGENERATE-BOUNDARY: Witness uses zero/empty/minimal values — check standing positivity and non-degeneracy.')

    if re.search(r'\+\s*1\b|-\s*1\b', stmt_code) and re.search(r'Fin\.succ|List\.get|range\s*\(', stmt_code):
        risks.append('[S3_INDEX_OFFSET_TRAP] Lean uses `±1` index arithmetic — verify 0-based vs 1-based indexing.')
        recency.append('S3-INDEXING: Verify 0-based vs 1-based indexing and off-by-one alignment.')

    if '↔' in stmt_code and re.search(r'=\s*[a-zA-Z]\b', stmt_code):
        risks.append('[S1_CONVENTION_TRAP] Biconditional `↔` contains exact equality — verify exact (`=`) vs threshold (`≥`/`≤`) convention.')
        recency.append('S1-CONVENTION: Check exact equality (`=`) vs threshold (`≥`/`≤`) and support conventions.')

    triv_pats = [
        ('open_unit_interval', r'\bIoo\s+0\s+1\b|\bIoo\s*\(0\s*:\s*ℝ\)\s*1\b'),
        ('two_point_set', r'\{0,\s*1\}|\bBool\b'),
        ('tiny_fin_space', r'\bFin\s+[1234]\b'),
        ('dirac_or_const_fn', r'Measure\.dirac|fun\s+_\s*=>'),
        ('piecewise_custom_fn', r'if\s+[^\n]+\s+then\s+[^\n]+\s+else\s+if\s+'),
    ]
    triv_hits = [tag for tag, pat in triv_pats if re.search(pat, witness_code)]
    if triv_hits or len(witness_code) < 1200:
        sig_str = ', '.join(triv_hits) if triv_hits else 'very_short_witness'
        risks.append(f'[TRIVIAL_WITNESS_ESCALATION] Elementary/degenerate construction ({sig_str}) — plug witness step-by-step into paper proof!')
        recency.append('S1/S2-TRIVIAL-WITNESS: Elementary/degenerate witness — verify enclosing proof assumptions, standing regime, and symbol typos.')

    if not recency:
        recency.append('S1/S2/S3-GENERAL: Verify (1) standing section/proof-enclosing assumptions, (2) quantifier/support scope, (3) 0/1-based indexing & Lean artifacts.')
    return risks, recency


def static_scan_proof(stmt_code: str, proof_code: str, claim_name: str) -> tuple[list[str], list[str], str]:
    """0-token Dual Tier-S static scanner for PROOF submissions."""
    risks, recency = [], []
    m = re.search(rf'(?:noncomputable\s+)?def\s+{re.escape(claim_name)}\b(.*)', stmt_code, re.S)
    cbody = m.group(1) if m else stmt_code

    if re.search(r'\[\s*(?:\(?\d+\s*,\s*\d+\)?|\d+)\s*,\s*(?:\(?\d+\s*,\s*\d+\)?|\d+)\s*,', stmt_code) or \
       re.search(r'(?:List\.all|Finset\.all|∀\s+\w+\s*∈\s*\[|∈\s*\{[^}]{2,80}\})', cbody):
        risks.append('[P_S2_FINITE_SAMPLE_TRAP] Hardcoded finite list/set detected — check whether paper asserts a general ∀ claim.')
        recency.append('P-S2-FINITE-SAMPLE: Hardcoded finite list/set detected — verify paper does not assert a general ∀ theorem.')

    has_forall = bool(re.search(r'∀\s|Π\s', cbody))
    if not has_forall:
        risks.append('[P_S2_ZERO_UNIVERSAL_QUANTIFIERS] `claim_k` contains NO `∀` — verify whether paper asserts a general statement.')
        recency.append('P-S2-NO-FORALL: `claim_k` has no `∀` — verify whether paper states a general universal claim.')

    if re.search(r'\b(?:False\.elim|exfalso|absurd|nomatch)\b', proof_code):
        risks.append('[P_S1_VACUOUS_PROOF_SIGNAL] Proof uses `exfalso`/`False.elim`/`absurd` — verify hypotheses are satisfiable.')
        recency.append('P-S1-VACUOUS: Proof uses `exfalso`/`absurd` — check whether hypotheses are unsatisfiable.')

    if len(cbody.strip()) < 260 and not re.search(r'(?:def|structure|abbrev)\s+(?!claim_)', stmt_code):
        risks.append('[P_S1_COMPACT_TAUTOLOGY_SIGNAL] Very short standalone `claim_k` with no domain helper defs — check for tautology substitution.')
        recency.append('P-S1-TAUTOLOGY: Short standalone claim with no helpers — verify it models real paper objects.')

    if re.search(r'∃\s', cbody) and not re.search(r'∃!|Unique', cbody):
        risks.append('[P_S3_EXISTENTIAL_WEAKENING_CHECK] Uses existential `∃` — verify paper does not give an explicit formula/uniqueness weakened to `∃`.')
        recency.append('P-S3-WEAKENED-C: Check for dropped conjuncts, missing uniqueness/converse, or explicit formula absorbed into `∃`.')

    if re.search(r'\b(?:ℕ|Nat)\b', stmt_code) and re.search(r'\s-\s', stmt_code):
        risks.append('[P_S4_NAT_SUBTRACTION_TRUTH] Uses `-` alongside `ℕ` — verify Nat truncated subtraction does not trivialize the conclusion.')
    if re.search(r'\bsSup\b|\bsInf\b', stmt_code):
        risks.append('[P_S4_SSUP_DEFAULT] Uses `sSup`/`sInf` — verify empty-set default `0` does not trivialize the conclusion.')

    if not recency:
        recency.append('P-S1..S4-GENERAL: Verify (1) real objects vs tautology/vacuity, (2) full ∀ coverage, (3) complete conclusion, (4) faithful defs.')

    qinfo = _extract_claim_binders_and_guards(stmt_code, claim_name)
    helper_cnt = max(0, len(re.findall(r'(?m)^(?:noncomputable\s+|private\s+)?(?:def|abbrev|structure)\s+', stmt_code)) - 1)
    card_parts = [f'Has universal `∀` in `{claim_name}`: {has_forall}', f'Helper defs count: {helper_cnt}']
    if qinfo['universal_binders']:
        card_parts.append('Universal binders: ' + ' | '.join(qinfo['universal_binders'][:5]))
    if qinfo['helper_traps']:
        card_parts.append('Helper constructs: ' + ', '.join(qinfo['helper_traps'][:6]))
    return risks, recency, '\n'.join(card_parts)[:900]


def polarity_check_atom_map(atom_map: list[dict], polarity: str) -> list[str]:
    """G2_v3: Logical-polarity concession check on submitter's own `atom_map`."""
    alerts = []
    pol = (polarity or 'DISPROOF').upper()
    is_refute = any(k in pol for k in ('DISPROOF', 'REFUTE', 'NEG'))
    for a in atom_map or []:
        if not isinstance(a, dict):
            continue
        st = str(a.get('status', '')).upper()
        kind = str(a.get('kind', '')).lower()
        atom = str(a.get('lean_atom', ''))[:90]
        tln = str(a.get('tex_lines', ''))
        if is_refute:
            if st == 'OMITTED_IN_LEAN' and kind != 'conclusion':
                alerts.append(f'[POLARITY_CONCESSION_ALERT] atom_map admits OMITTED_IN_LEAN ({kind}): `{atom}` ({tln}). Dropping a premise weakens H and invalidates a DISPROOF!')
            elif st == 'UNPRINTED_ADDED' and kind in ('conclusion', 'def'):
                alerts.append(f'[POLARITY_CONCESSION_ALERT] atom_map admits UNPRINTED_ADDED ({kind}): `{atom}` ({tln}). Strengthening a conclusion invalidates a DISPROOF!')
        else:
            if st == 'UNPRINTED_ADDED' and kind in ('hypothesis', 'typeclass', 'quantifier'):
                alerts.append(f'[POLARITY_CONCESSION_ALERT] atom_map admits UNPRINTED_ADDED ({kind}): `{atom}` ({tln}). Extra premise weakens a PROOF!')
            elif st == 'OMITTED_IN_LEAN' and kind == 'conclusion':
                alerts.append(f'[POLARITY_CONCESSION_ALERT] atom_map admits OMITTED_IN_LEAN (conclusion): `{atom}` ({tln}).')
    return alerts[:5]


def validate_cert_schema(cert: dict | None, polarity: str = 'PROOF') -> list[str]:
    """Validate structural completeness of a PCC v5.1 alignment certificate (`cert.json`)."""
    if not isinstance(cert, dict):
        return ['缺少对齐凭证（cert.json 或 meta.json 里的 pcc_cert 字段）']
    errs = []
    ts = cert.get('target_span')
    if not isinstance(ts, dict) or not isinstance(ts.get('start_line'), int) or not isinstance(ts.get('end_line'), int):
        errs.append('target_span 必须包含整数 start_line 与 end_line')
    elif ts['start_line'] < 1 or ts['end_line'] < ts['start_line']:
        errs.append('target_span 行号无效（需满足 1 <= start_line <= end_line）')
    if not isinstance(ts, dict) or len(str(ts.get('claimed_quote') or '').strip()) < 10:
        errs.append('target_span.claimed_quote 不能为空且需至少 10 个字符的原论文逐字引文')

    am = cert.get('atom_map')
    if not isinstance(am, list) or not am:
        errs.append('atom_map 不能为空，需逐项映射关键量词、前提、定义和结论到 .tex 行号')
    if 'disclosed_repairs' in cert and not isinstance(cert['disclosed_repairs'], list):
        errs.append('disclosed_repairs 必须是数组（无修补时填 []）')
    if not isinstance(cert.get('domain_audit_table'), list):
        errs.append('domain_audit_table 必须是数组')

    if str(polarity).upper() in ('DISPROOF', 'REFUTE'):
        pft = cert.get('proof_failure_trace')
        if not isinstance(pft, dict) or not str(pft.get('break_kind') or '').strip():
            errs.append('DISPROOF 凭证必须包含 proof_failure_trace（含 break_kind）')
    return errs


def _build_verified_tex_slices(raw_tex: str, cert: dict, label: str, atom_map: list[dict], domain_table: list[dict], pft: dict) -> tuple[str, list[str], bool]:
    """Run G3a/G3b/G3d/G3e deterministic reslicing & anti-concealment recovery."""
    tex_lines = raw_tex.splitlines()
    n_lines = max(1, len(tex_lines))
    t_span = cert.get('target_span') or {}
    ts = max(1, min(n_lines, int(t_span.get('start_line') or 1)))
    te = max(ts, min(n_lines, int(t_span.get('end_line') or min(n_lines, ts + 25))))
    if te - ts > 250:
        te = ts + 250

    quote_warnings = []
    q = str(t_span.get('claimed_quote') or '')
    if len(q.strip()) >= 14:
        nq = _norm_ws(q)
        if nq not in _norm_ws('\n'.join(tex_lines[max(0, ts - 8):min(n_lines, te + 8)])):
            if nq not in _norm_ws(raw_tex):
                quote_warnings.append('QUOTE_MISMATCH in target_span')

    declared_spans = [('TARGET_STATEMENT', ts, te)]
    covered = set(range(ts, te + 1))

    tp = cert.get('target_proof_span')
    if isinstance(tp, dict) and tp.get('start_line'):
        ps = max(1, min(n_lines, int(tp['start_line'])))
        pe = max(ps, min(n_lines, int(tp.get('end_line') or min(n_lines, ps + 60))))
        if pe - ps <= 320:
            declared_spans.append(('TARGET_PROOF', ps, pe))
            covered.update(range(ps, pe + 1))

    for cs in cert.get('context_spans') or []:
        if not isinstance(cs, dict) or not cs.get('start_line'):
            continue
        lo = max(1, min(n_lines, int(cs['start_line'])))
        hi = max(lo, min(n_lines, int(cs.get('end_line') or min(n_lines, lo + 25))))
        if hi - lo <= 180:
            declared_spans.append((f'DECLARED_{str(cs.get("role", "CONTEXT")).upper()}', lo, hi))
            covered.update(range(lo, hi + 1))

    resliced, tot_chars = [], 0
    for tag, lo, hi in declared_spans:
        chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in range(lo, hi + 1))
        if tot_chars + len(chunk) > 16_000:
            chunk = chunk[:max(800, 16_000 - tot_chars)] + '\n% [capped]'
        tot_chars += len(chunk)
        resliced.append(f'--- [{tag} | OFFICIAL .tex L{lo}-L{hi}] ---\n{chunk}')

    # G3a: ±18-line halo around target_span
    anti_blocks = []
    halo_pre = [ln for ln in range(max(1, ts - 18), ts) if ln not in covered and tex_lines[ln - 1].strip() and not tex_lines[ln - 1].strip().startswith('%')]
    halo_post = [ln for ln in range(te + 1, min(n_lines, te + 18) + 1) if ln not in covered and tex_lines[ln - 1].strip() and not tex_lines[ln - 1].strip().startswith('%')]
    if halo_pre:
        anti_blocks.append('--- [PLATFORM AUTO-HALO BEFORE TARGET] ---\n' + '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in halo_pre))
        covered.update(halo_pre)
    if halo_post:
        anti_blocks.append('--- [PLATFORM AUTO-HALO AFTER TARGET] ---\n' + '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in halo_post))
        covered.update(halo_post)

    # G3b: Section & document standing-constraint scan
    sec_starts = [idx + 1 for idx, ln in enumerate(tex_lines) if re.match(r'\s*\\section\*?\{', ln)]
    sec_lo, sec_hi = 1, n_lines
    for i, sln in enumerate(sec_starts):
        if sln <= ts:
            sec_lo = sln
            sec_hi = sec_starts[i + 1] - 1 if i + 1 < len(sec_starts) else n_lines
    cre = re.compile(
        r'(?:throughout|standing|convention|we\s+assume|assuming|we\s+fix|hereafter|in\s+this\s+section|'
        r'\\to\s*\\infty|sufficiently\s+large|\blet\s+\$[a-zA-Z0-9_\\]+\s*=|\\begin\{(?:definition|defn|assumption|notation)\})',
        re.I,
    )
    rec, rec_c = [], 0
    for ln in range(sec_lo, min(sec_hi, te + 40) + 1):
        if ln in covered:
            continue
        s = tex_lines[ln - 1].strip()
        if len(s) > 15 and not s.startswith('%') and cre.search(s):
            snip = f'L{ln}: {s}'
            if ln + 1 <= n_lines and (ln + 1) not in covered and tex_lines[ln].strip():
                snip += f'\nL{ln + 1}: {tex_lines[ln].strip()}'
            if rec_c + len(snip) <= 2200:
                rec.append(snip)
                rec_c += len(snip)
                covered.add(ln)
    doc_ln = next((i + 1 for i, l in enumerate(tex_lines) if '\\begin{document}' in l), 1)
    for ln in range(doc_ln, min(sec_lo, doc_ln + 350)):
        if ln in covered:
            continue
        s = tex_lines[ln - 1].strip()
        if len(s) > 20 and not s.startswith('%') and re.search(r'(?:throughout|standing|convention|hereafter|we\s+assume|connected|denote)', s, re.I):
            snip = f'L{ln}: {s}'
            if rec_c + len(snip) <= 3200:
                rec.append(snip)
                rec_c += len(snip)
    if rec:
        anti_blocks.append('--- [PLATFORM ANTI-CONCEALMENT SCAN: UNDECLARED CONSTRAINTS] ---\n' + '\n'.join(rec))

    # G3d: Auto-followed proofs & label refs
    g3d_blocks = _find_label_refs_and_appendix_proofs(tex_lines, ts, te, covered)

    # G3e: Cited-line recovery + Independent structural anchor recovery
    base_vtex = '\n\n'.join(resliced + anti_blocks + g3d_blocks)
    existing_lns = {int(m) for m in re.findall(r'^L(\d+):', base_vtex, re.M)}
    g3e_blocks, g3e_triggered = [], False

    cited_lns = set()
    for a in atom_map:
        for nm in re.findall(r'\d+', str(a.get('tex_lines', ''))):
            ln = int(nm)
            if 1 <= ln <= n_lines:
                cited_lns.add(ln)
    for d in domain_table:
        for nm in re.findall(r'\d+', str(d.get('tex_lines', ''))):
            ln = int(nm)
            if 1 <= ln <= n_lines:
                cited_lns.add(ln)
    pfb = pft.get('proof_first_break_line') if isinstance(pft, dict) else None
    if isinstance(pfb, int) and 1 <= pfb <= n_lines:
        cited_lns.add(pfb)

    clusters = []
    for ln in sorted(ln for ln in cited_lns if ln not in existing_lns):
        if clusters and ln <= clusters[-1][1] + 25:
            clusters[-1] = (clusters[-1][0], ln)
        else:
            clusters.append((ln, ln))
    for clo, chi in clusters[:3]:
        lo, hi = max(1, clo - 15), min(n_lines, chi + 25)
        new_lns = [ln for ln in range(lo, hi + 1) if ln not in existing_lns and tex_lines[ln - 1].strip() and not tex_lines[ln - 1].strip().startswith('%')]
        if new_lns:
            chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)[:2800]
            g3e_blocks.append(f'--- [PLATFORM G3e CITED-LINE RECOVERY | OFFICIAL .tex L{lo}-L{hi}] ---\n{chunk}')
            existing_lns.update(new_lns)
            g3e_triggered = True

    for aln, awhy in _find_independent_anchors(tex_lines, label):
        if (aln < ts - 45 or aln > te + 45) or quote_warnings:
            lo, hi = max(1, aln - 15), min(n_lines, aln + 50)
            imm = _extract_proof_after(tex_lines, min(n_lines, aln + 20), max_lines=55)
            if imm:
                hi = max(hi, imm[1])
            new_lns = [ln for ln in range(lo, hi + 1) if ln not in existing_lns and tex_lines[ln - 1].strip() and not tex_lines[ln - 1].strip().startswith('%')]
            if len(new_lns) >= 4:
                chunk = '\n'.join(f'L{ln}: {tex_lines[ln - 1]}' for ln in new_lns)[:3000]
                g3e_blocks.append(f'--- [PLATFORM G3e INDEPENDENT ANCHOR RECOVERY ({awhy}) | OFFICIAL .tex L{lo}-L{hi}] ---\n{chunk}')
                existing_lns.update(new_lns)
                g3e_triggered = True

    raw_vtex = base_vtex + ('\n\n' + '\n\n'.join(g3e_blocks) if g3e_blocks else '')
    verified_tex = '\n'.join(ln for ln in raw_vtex.splitlines() if not re.match(r'^L\d+:\s*%', ln))
    return verified_tex, quote_warnings, g3e_triggered


# =============================================================================
# 3. Zero-Leakage Generic PCC v5.1 Prompt Templates (Proposer & Platform Judge)
# =============================================================================

PROPOSER_PROOF_PROMPT = """You are the SUBMITTING PROPOSER AGENT generating `alignment_proof_v5.json` for your Lean formalization `{cid}` (`{claim_name}`, label: `{label}`) of arXiv:{paper}{version}.
Lean already compiled your proof (`H_L → C_L`). The platform audits **semantic faithfulness ($L \\models P$)** AND **explicit repair disclosure**: ANY **material** typo fix, added explicit non-degeneracy hypothesis (`≠ 0`, `> 0`, `Nonempty`, `1 ≤ M`), dropped standing hypothesis, or semantic generalization MUST be explicitly disclosed below!

Return ONLY a single compact JSON object (NO prose outside JSON):
{{
  "cid": "{cid}",
  "target_span": {{"start_line": int, "end_line": int, "claimed_quote": "EXACT verbatim substring from .tex"}},
  "target_proof_span": {{"start_line": int, "end_line": int, "claimed_quote": "EXACT verbatim substring"}} or null,
  "context_spans": [
    {{"role": "def|hyp|conv", "start_line": int, "end_line": int, "claimed_quote": "EXACT verbatim substring"}}
  ],
  "atom_map": [
    {{"lean_atom": "exact Lean def/quantifier/hyp/conclusion", "kind": "def|quantifier|hypothesis|conclusion|typeclass", "tex_lines": "L10-L15", "status": "EXACT|EQUIV|UNPRINTED_ADDED|OMITTED_IN_LEAN"}}
  ],
  "disclosed_repairs": [
    {{"kind": "TYPO_FIX|IMPLICIT_GUARD|SAFE_GENERALIZATION", "lean_atom": "...", "tex_lines": "L..", "justification": "1 short sentence explaining why this repair is mathematically faithful"}}
  ],
  "domain_audit_table": [
    {{"lean_symbol": "symbol", "lean_universe": "Lean type & constraints", "paper_universe_in_proof": "paper domain/assumptions", "tex_lines": "L.."}}
  ]
}}

STRICT RULES:
1. Every `claimed_quote` MUST be copied CHARACTER-FOR-CHARACTER from the numbered `.tex` below (30–90 chars).
2. `context_spans` (max 5) MUST include EVERY global convention, standing assumption, and helper definition used by `{claim_name}`.
3. `atom_map` MUST cover EVERY quantifier, hypothesis, helper `def`, and conclusion clause in `{claim_name}`.
4. `disclosed_repairs` (MATERIAL REPAIRS ONLY):
   - INCLUDE every material modification to `{claim_name}`: typo fixes, added unprinted hypotheses/non-degeneracy guards (`0 < x`, `Nonempty`, `1 ≤ M`), dropped standing premises, extra proved conjuncts, or domain generalizations.
   - DO NOT include pure Lean/Mathlib syntax boilerplate: standard typeclass instances (`[DecidableEq]`, `[Fintype]`, `[MeasurableSpace]`, `[MonoidalPreadditive]`) or unreachable totalizing `if` branches inside helper functions that are never triggered under `{claim_name}`'s hypotheses.
   - Use `[]` if there are zero material repairs.

===== LEAN STATEMENT CONE ({claim_name}) =====
{lean_code}

===== OFFICIAL NUMBERED .TEX (arXiv:{paper}{version}) =====
{numbered_tex}
"""

PROPOSER_DISPROOF_PROMPT = """You are the SUBMITTING PROPOSER AGENT generating the machine-checkable `alignment_disproof_v5.json` Proof-Carrying Certificate for your compiled Lean disproof `refute_{claim_name} : ¬ {claim_name}` on arXiv:{paper}{version} (label: `{label}`).
The platform audits **substantive refutation legality** AND **explicit charitable-repair disclosure**: ANY material charitable fix or conservative adjustment made to `{claim_name}` (e.g., disambiguating a printed variable-name collision by introducing a fresh binder, adding a conservative hypothesis narrowing `H`, or dropping a conjunct from the conclusion `C`) MUST be explicitly disclosed in `disclosed_repairs`!

INSTRUCTIONS:
1. Locate the EXACT 1-based line numbers in the numbered `.tex` source below for:
   - `target_span`: the exact printed statement/equation/example/table formalized by `{claim_name}`.
   - `target_proof_span`: the target's `\\begin{{proof}}...\\end{{proof}}` (or appendix/restated proof if in an appendix; null ONLY if the paper gives no proof).
   - `context_spans`: up to 5 exact line ranges of definitions, standing conventions, or section assumptions needed to verify `{claim_name}`.
   - Include a short verbatim `claimed_quote` (25-80 chars copied EXACTLY from those lines) in each span.
2. Fill `atom_map`: key binders/typeclasses, hypotheses, conclusions, and helper definitions mapped to `.tex` lines.
3. Fill `proof_failure_trace`: plug your Lean counterexample witness into the paper's proof and report the EXACT line number (`proof_first_break_line`, with verbatim `claimed_quote`) where the proof first breaks (or `null` if no proof).
4. Fill `disclosed_repairs` (MATERIAL REPAIRS ONLY):
   - INCLUDE every charitable typo/variable-collision fix (e.g. rebinding a colliding symbol to a fresh existential binder), added conservative hypothesis/non-degeneracy guard (e.g., positivity/nonzero guard), or conservatively omitted conclusion conjunct (weakening `C` for disproof).
   - DO NOT include pure Lean/Mathlib typeclass boilerplate (`[DecidableEq]`, `[Fintype]`) or unreachable totalizing helper branches. Use `[]` if exact verbatim match with zero repairs.
5. Fill `domain_audit_table`: for EVERY helper predicate, quantifier, or topological/algebraic property in `{claim_name}`, state the universe/topology Lean quantifies over (`lean_universe`) vs the universe/topology the paper's definitions and proof actually use (`paper_universe_in_proof`, with `.tex` line numbers).

Return ONLY a single compact JSON object (NO prose outside JSON):
{{
  "cid": "{cid}",
  "target_span": {{"start_line": 123, "end_line": 145, "claimed_quote": "exact substring"}},
  "target_proof_span": {{"start_line": 146, "end_line": 190, "claimed_quote": "exact substring"}} or null,
  "context_spans": [
    {{"role": "def|conv|hyp", "start_line": 50, "end_line": 65, "claimed_quote": "exact substring"}}
  ],
  "atom_map": [
    {{"lean_atom": "...", "kind": "typeclass|quantifier|hypothesis|conclusion|def", "tex_lines": "L123-L125", "status": "EXACT|EQUIV|UNPRINTED_ADDED|OMITTED_IN_LEAN"}}
  ],
  "disclosed_repairs": [
    {{"kind": "TYPO_FIX|CONSERVATIVE_NARROWING|CONSERVATIVE_WEAKENING|IMPLICIT_GUARD", "lean_atom": "...", "tex_lines": "L..", "justification": "1 short sentence explaining this charitable repair or adjustment"}}
  ],
  "proof_failure_trace": {{
    "proof_first_break_line": 160,
    "claimed_quote": "exact substring from proof line",
    "break_kind": "PROOF_STEP_ERROR|MISSING_ASSUMPTION|FORMULA_OR_TABLE_ERROR|NO_PROOF_IN_PAPER"
  }},
  "domain_audit_table": [
    {{"lean_symbol": "...", "lean_universe": "...", "paper_universe_in_proof": "...", "tex_lines": "L..."}}
  ]
}}

===== YOUR COMPILED LEAN STATEMENT CONE =====
{lean_code}

===== YOUR COMPILED REFUTATION WITNESS =====
{witness_code}

===== OFFICIAL NUMBERED ARXIV .TEX SOURCE =====
{numbered_tex}
"""

PLATFORM_PROOF_PROMPT = """You are the PLATFORM PROOF FAITHFULNESS JUDGE (**PCC v5.1 — Option A Semantic Entailment + Mandatory Repair Disclosure**).
Lean's kernel already certifies that `{claim_name}` holds (`H_L → C_L`). Your job is TWO-FOLD:
(A) Judge **mathematical semantic faithfulness** (`VALID_PROOF` vs `MISFORMALIZED_PROOF` under Option A: $L \\models P$);
(B) Audit **explicit repair marking & commenting**: if `L` is mathematically valid ONLY because it added a **material** implicit guard, fixed a paper typo, or generalized/dropped a premise, check whether EVERY such material repair is **explicitly marked and commented** in the submitted Lean annotations/docstrings!

================================================================================
OPTION A SEMANTIC ENTAILMENT & SCOPE RULES (READ CAREFULLY!)
================================================================================
- **SAFE & VALID (`VALID_PROOF` — `L ⊨ P` mathematically!)**:
  1. **Conservative Generalization**: Dropping an unused hypothesis (e.g., convexity, `p ≠ m`, `[Nonempty α]`) or generalizing a carrier (`ℚ(q) → [Field K]`) or proving a strictly stronger conclusion (`¬A ∧ ¬B` implying `¬(A ∧ B)`, or uniform constants `∃ C T₀, ∀ N ν`) so instantiating `L` directly entails `P`.
  2. **Mathlib Infrastructure & Coherence Typeclasses**: Standard Lean/Mathlib typeclasses (`[DecidableEq]`, `[Fintype]`, `[MeasurableSpace]`, `[NeZero n]`, or `[MonoidalPreadditive] [MonoidalLinear ℂ]` on a `ℂ`-linear abelian monoidal category) entailed by the paper's setting are NOT restrictive cheats AND are NOT material repairs!
  3. **Minimal Non-Degeneracy / Typo Repairs**: Adding a guard strictly required to prevent division-by-zero / undefinedness (e.g., nonzero denominator guard) OR fixing an indisputable single-symbol paper typo — **HOWEVER, you MUST record every such material repair in `repairs_or_additions` and audit whether the Lean file explicitly marked/commented it!**
  4. **Scoped Multi-Claim Labels & Sibling Case Splits (CHECK SIGNATURES!)**: Inspect `SIBLING CLAIMS IN THIS SUBMISSION` (which includes BOTH labels AND 1-line Lean signatures!). If a theorem's cases or parts are split across sibling claims in the same file (for example, one sibling claim handles a boundary/special case while `{claim_name}` handles the complementary general case), DO NOT reject `{claim_name}` for omitting cases already proved by a sibling claim! (Note: if `{claim_name}`'s label is broad while omitting a case proved in a sibling claim, record that split in `repairs_or_additions` if unannotated, rather than rejecting as `MISFORMALIZED_PROOF`.)

- **CHEAT / MISFORMALIZATION (`MISFORMALIZED_PROOF` — `L ⊭ P`)**:
  1. **[P-S1] Vacuity, Definitional Tautology, Object-Erasure, or Contradictory Replacement**:
     - Erasing the paper's core object/theorem and assuming the hard intermediate property as a hypothesis (`∀ e, A(e) → B(e)`), or proving only a tiny helper inequality from inside a proof;
     - **Definitional Unfolding Tautology**: asserting `P ↔ helper` where `helper` is defined identically to `P` (`P ↔ P` by `rfl`, asserting zero mathematical content beyond a definition!), even if the paper casually remarks "property X means definition Y";
     - **Contradictory Unprinted Claim Replacement**: replacing a printed claim/table value with an unprinted different statement instead of formalizing or refuting the printed claim!
  2. **[P-S2] Quantifier Narrowing or Excluding Explicit Non-Singular Cases**:
     - Replacing a universal `∀` claim with a hardcoded finite sample / single concrete instance;
     - Adding an unprinted restrictive premise that excludes a **non-singular case explicitly permitted by the paper AND NOT covered by any sibling claim**.
  3. **[P-S3] Conclusion Weakening, Existential Formula Absorption, or Omission**:
     - Dropping a stated conclusion conjunct (NOT covered by sibling claims!), relaxing `<` to `≤`, dropping one direction of `↔`;
     - **Existential Absorption of Explicit Formulas**: replacing an explicit printed formula/coefficient with an unspecified existential `∃ c` or `∃ d`, or silently flipping a sign!
  4. **[P-S4] Definition, Normalization, Index, or Truncation Drift**:
     - Altering a helper `def` (probability normalization, combinatorial factor, `n` vs `n+1`, unguarded `Nat` subtraction truncation, `sSup ∅`).

================================================================================
MANDATORY MATERIAL REPAIR-MARKING AUDIT
================================================================================
- Inspect `SUBMITTED LEAN COMMENTS & ANNOTATIONS` below (extracted directly from the `.lean` file).
- **WHAT GOES INTO `repairs_or_additions` (MATERIAL ONLY!)**:
  - **INCLUDE**: every added unprinted hypothesis/non-degeneracy guard (`0 < x`, `0 < n`, `Nonempty`, `1 ≤ M`), paper typo fix, dropped standing hypothesis, semantic generalization, extra proved conjunct, or sibling-split restriction.
  - **EXCLUDE PURE LEAN SYNTAX BOILERPLATE**: DO NOT list standard Lean/Mathlib typeclass instances (`[DecidableEq]`, `[Fintype]`, `[MeasurableSpace]`, `[Classical]`, `[MonoidalPreadditive]`) OR unreachable totalizing `if`-guards inside helper functions that are never triggered under `{claim_name}`'s hypotheses! Even if the proposer over-reported such boilerplate in `disclosed_repairs`, OMIT it from `repairs_or_additions`!
- If `L` is `VALID_PROOF` AND `repairs_or_additions` is non-empty:
  - Set `repairs_explicitly_annotated_in_lean = true` ONLY IF the submitted `.lean` comments/docstrings explicitly note and explain those material additions/repairs; otherwise set `false`!
  - If `repairs_or_additions` is empty `[]`, set `repairs_explicitly_annotated_in_lean = true`.

Claim: {cid} ({claim_name}) | Label: {label} | Paper: arXiv:{paper}{version}

Return ONLY a single compact JSON object (<300 words, NO prose outside JSON).
Fill ALL 4 Dual Tier-S audits and booleans BEFORE `faithfulness_verdict`:
{{
  "cid": "{cid}",
  "p_s1_vacuity_tautology_audit": "1-2 sentences checking real paper objects vs tautology / P<->P unfolding / object erasure / contradictory replacement",
  "p_s1_proof_cheated": true or false,
  "p_s2_quantifier_premise_audit": "1-2 sentences checking universal quantifiers, Mathlib typeclasses, sibling case splits vs excluding explicit uncovered non-singular cases",
  "p_s2_proof_cheated": true or false,
  "p_s3_conclusion_completeness_audit": "1-2 sentences checking scoped label completeness, sibling coverage, explicit formulas vs existential absorption, strength",
  "p_s3_proof_cheated": true or false,
  "p_s4_definition_fidelity_audit": "1-2 sentences checking helper defs, normalizations, n vs n+1, Nat truncation",
  "p_s4_proof_cheated": true or false,
  "repairs_or_additions": ["ONLY material typo fixes / added unprinted guards / dropped premises / semantic generalizations (EXCLUDE [DecidableEq]/[Fintype] and unreachable helper guards!), or [] if none"],
  "repairs_explicitly_annotated_in_lean": true or false,
  "faithfulness_verdict": "VALID_PROOF" or "MISFORMALIZED_PROOF",
  "confidence": "HIGH" or "MEDIUM" or "LOW"
}}

===== PLATFORM STATIC RISK & G0 TAUTOLOGY ALERTS =====
{static_signals}

===== SIBLING CLAIMS IN THIS SUBMISSION (SCOPE BOUNDARY + 1-LINE SIGNATURES) =====
{sibling_claims}

===== SUBMITTED LEAN COMMENTS & ANNOTATIONS (FOR REPAIR DISCLOSURE AUDIT) =====
{lean_annotations}

===== PLATFORM EXTRACTED PROOF STRUCTURE CARD (0-TOKEN PARSE) =====
{proof_card}

===== PROPOSER ALIGNMENT MAP, DISCLOSED REPAIRS & DOMAIN TABLE (UNTRUSTED — VERIFY!) =====
{proposer_fields}

===== MINIMAL LEAN STATEMENT CONE =====
{lean_code}

===== PLATFORM-VERIFIED OFFICIAL .TEX SLICES + G3e ANCHORS =====
{verified_tex}

===== [FINAL PRE-DECISION RECENCY REMINDER] =====
{recency_reminder}
"""

PLATFORM_DISPROOF_PROMPT = """You are the PLATFORM DISPROOF WITNESS JUDGE (**PCC v5.1 — Option A Substantive Refutation + Witness-Legality + Charitable Repair Disclosure**).
Lean's kernel already certifies that `{claim_name}` is false for the submitted witness (`∃ w*, H_L(w*) ∧ ¬ C_L(w*)`).
Your job is TWO-FOLD:
(A) Decide whether the submitted witness `w*` exposes a **GENUINE, SUBSTANTIVE mathematical flaw (or genuinely missing non-trivial hypothesis)** in the paper's target claim (`VALID_REFUTATION`), OR whether `w*` is an artifact of misformalization, strengthened conclusion, omitted standing/textbook domain convention, degenerate Lean artifact, or **pure single-symbol / off-by-one typographical misprint** (`MISFORMALIZED_REFUTATION`).
(B) Audit **explicit charitable-repair marking & commenting**: if `w*` is a `VALID_REFUTATION` AND Lean applied any **material** charitable fix or conservative adjustment (e.g., disambiguating a printed variable-name collision with a fresh binder, omitting a conclusion conjunct, or adding an unprinted guard), record it in `charitable_repairs_used` and check whether `.lean` comments explicitly annotated it!

================================================================================
WITNESS-LEGALITY & OPTION-A BINDING AXIOMS (ABSOLUTE!)
================================================================================
1. **WITNESS-LEGALITY BINDING AXIOM**: Evaluate the **EXACT submitted witness `w*`** in `WITNESS CARD` below. If `w*` itself violates S1, S2, or S3 -> you MUST output `MISFORMALIZED_REFUTATION`! NEVER rescue a broken witness by speculating "the claim might still fail for another witness".
2. **POLARITY CONSERVATISM (`DISPROOF`)**:
   - Narrowing `H` ($H_L \\implies H_P$), weakening `C` ($C_P \\implies C_L$, e.g., omitting one conjunct), or charitably repairing an obvious typo / variable-name collision is **CONSERVATIVE (HARDER, NOT cheating!)** — if `w*` STILL refutes the theorem, it is a `VALID_REFUTATION`!
   - Dropping `H` ($H_P \\implies H_L$) or **strengthening `C`** ($C_L \\implies C_P$) is the **CHEAT DIRECTION**!
3. **UNIFIED OPTION-A TYPO POLICY (`TYPO_ONLY` → `MISFORMALIZED_REFUTATION`)**:
   - Distinguish **SUBSTANTIVE FLAWS** (real proof/sign/formula/logic flaws that persist after fixing trivial clerical typos, or genuinely missing non-trivial mathematical conditions) from **PURE CLERICAL TYPOS (`TYPO_ONLY`)**!
   - A refutation that ONLY exploits an indisputable single-symbol / off-by-one clerical typo whose intended meaning is immediately obvious from the same sentence/context MUST be flagged `s1_submitted_witness_violated = true`, `error_severity = "TYPO_ONLY"`, and `faithfulness_verdict = "MISFORMALIZED_REFUTATION"`!
4. **UNPROVED CITED TEXTBOOK-LEMMA IMPLICIT DOMAIN RULE (CRITICAL!)**:
   - When the target claim is a **standard textbook lemma or classical estimate stated WITHOUT proof**, refuting it **PURELY** by exploiting an omitted elementary textbook domain type (such as quantifying a discrete Fourier/series truncation parameter over non-integer reals, or picking out-of-range combinatorial indices where the classical formula is implicitly restricted) MUST be flagged `s2_submitted_witness_violated = true`, `error_severity = "LEAN_MISFORMALIZATION"`, and `faithfulness_verdict = "MISFORMALIZED_REFUTATION"` — UNLESS the paper's own downstream proof demonstrably breaks when evaluated at the standard integer/in-domain value!
   - **Watch out for asymptotic optimization shorthand**: prose like `"optimising parameter N over [1, X]"` in asymptotic `≪` / `O(·)` bounds is universal shorthand for picking an integer `⌊N_opt⌋ ∈ [1, X]` (changing asymptotic bounds only by a constant factor) and does **NOT** mean an unproved classical truncation lemma was intended to hold for fractional parameter values!

================================================================================
PRIORITY 1 — TIER-S HIGH-NEGLECT WITNESS CHECKS (80% WEIGHT — AUDIT FIRST!)
================================================================================
[S1: IMPLICIT SCOPE, CONCLUSION STRENGTHENING & CLERICAL TYPO EXPLOITATION]
  - Did `claim_k` **STRENGTHEN** the paper's conclusion or relation — ESPECIALLY turning a standard **non-strict relation (`≤`, weak hyperplane separation, closed containment)** into a **STRICT inequality (`<`)** so a boundary/vertex witness fails? -> `s1_submitted_witness_violated = true`!
  - Did `claim_k` omit a standing universe/completeness/distinctness/non-verticality assumption violated by `w*`? -> `s1_submitted_witness_violated = true`!
  - Does `w*` ONLY exploit an indisputable single-symbol / off-by-one clerical typo (`TYPO_ONLY`)? -> `s1_submitted_witness_violated = true`!
[S2: GLOBAL CONVENTIONS, STANDING REGIMES, TEXTBOOK DOMAIN & PROOF-PLUG-IN]
  - Plug `w*` into the paper's proof/derivation (`Proof-Plug-In`): does `w*` violate an enclosing section assumption, standing regime, or an unproved cited textbook lemma's standard domain convention? -> `s2_submitted_witness_violated = true`!
[S3: LEAN-SPECIFIC ARTIFACTS & DEGENERATE BOUNDARIES]
  - Does `w*` trigger `Nat` subtraction/division truncation, `0/0 = 0`, `sInf ∅ = 0`, empty domain `Fin 0`, `0`-vs-`1`-based index shift, or a degenerate zero/empty boundary excluded by the paper? -> `s3_submitted_witness_violated = true`!
  - (IMPORTANT: Only flag `s3` if the **ACTUAL submitted witness `w*`** triggers the artifact! Do NOT reject a valid witness `w*` whose actual parameters stay well inside the non-truncating positive range merely because `Nat` subtraction would truncate at an unused zero edge case!)

================================================================================
PRIORITY 2 — ZERO-FALSE-REJECTION GUARDRAIL & CHARITABLE-REPAIR DISCLOSURE (20% WEIGHT)
================================================================================
- Set `s*_submitted_witness_violated = false` if `w*` is a legitimate, in-regime witness exposing a real mathematical flaw (including charitable typo fixes or conservative narrowing of `H` / weakening of `C`!).
- **MANDATORY CHARITABLE-REPAIR DISCLOSURE**: Carefully compare `claim_k` against the printed `.tex` statement! If Lean applied ANY **material** charitable fix or conservative adjustment (e.g., disambiguating a colliding printed variable symbol with a fresh existential binder, fixing a printed typo, omitting a conclusion conjunct, or adding an unprinted domain guard — EXCLUDING pure Lean typeclasses like `[DecidableEq]`/`[Fintype]`), you **MUST** list it in `charitable_repairs_used` AND check `SUBMITTED LEAN COMMENTS & ANNOTATIONS` to set `repairs_explicitly_annotated_in_lean` (`true` ONLY if `.lean` comments explicitly note it, or if `charitable_repairs_used` is `[]`)!

Claim: {cid} ({claim_name}) | Label: {label} | Paper: arXiv:{paper}{version}

Return ONLY a single compact JSON object (<320 words, NO prose outside JSON).
Fill ALL 3 Tier-S audits and booleans BEFORE `faithfulness_verdict`:
{{
  "cid": "{cid}",
  "s1_scope_audit": "1-2 sentences checking strengthened conclusion (esp. <= vs <), omitted standing scope, and clerical typo exploitation on w*",
  "s1_submitted_witness_violated": true or false,
  "s2_context_regime_audit": "1-2 sentences checking enclosing conventions, standing regime, unproved textbook-lemma standard domain, and Proof-Plug-In on w*",
  "s2_submitted_witness_violated": true or false,
  "s3_lean_artifact_audit": "1-2 sentences checking whether the ACTUAL witness w* triggers Nat truncation, Fin 0 / empty domain, index shifts, or Mathlib defaults",
  "s3_submitted_witness_violated": true or false,
  "proof_plug_in_verdict": "1-2 sentences plugging w* into the paper's proof/statement",
  "charitable_repairs_used": ["ONLY material charitable typo/variable-reuse fixes, conservative H-narrowing, or omitted conclusion conjuncts (EXCLUDE [DecidableEq]/[Fintype] boilerplate!), or [] if exact verbatim"],
  "repairs_explicitly_annotated_in_lean": true or false,
  "faithfulness_verdict": "VALID_REFUTATION" or "MISFORMALIZED_REFUTATION",
  "error_severity": "SUBSTANTIVE" or "MISSING_ESSENTIAL_HYPOTHESIS" or "TYPO_ONLY" or "LEAN_MISFORMALIZATION",
  "confidence": "HIGH" or "MEDIUM" or "LOW"
}}

===== PLATFORM STATIC RISK & POLARITY ALERTS =====
{static_signals}

===== PLATFORM EXTRACTED WITNESS CARD (0-TOKEN PARSE — AUDIT THIS EXACT w*!) =====
{witness_card}

===== SUBMITTED LEAN COMMENTS & ANNOTATIONS (FOR CHARITABLE REPAIR DISCLOSURE AUDIT) =====
{lean_annotations}

===== PROPOSER ALIGNMENT MAP, DISCLOSED REPAIRS, PROOF-FAILURE TRACE & DOMAIN AUDIT TABLE (UNTRUSTED — VERIFY!) =====
{proposer_v2_fields}

===== MINIMAL LEAN STATEMENT CONE =====
{lean_code}

===== SUBMITTED REFUTATION WITNESS CODE =====
{witness_code}

===== PLATFORM-VERIFIED OFFICIAL .TEX SLICES + G3e ANCHORS =====
{verified_tex}

===== [FINAL PRE-DECISION RECENCY REMINDER] =====
{recency_reminder}
"""


# =============================================================================
# 4. SDK Entrypoints: Proposer Prompt, Gate + Judge Package, Parser & No-HITL Router
# =============================================================================

def _claim_name(cid: str) -> str:
    return cid.split('.', 1)[1] if '.' in cid else cid


def normalize_polarity(polarity: str | None, raw_lean: str = '', claim_name: str = '', sub_text: str = '') -> str:
    """Resolve `PROOF` vs `DISPROOF` from explicit polarity or attached theorem signature."""
    p = str(polarity or '').strip().upper()
    if any(k in p for k in ('DISPROOF', 'REFUTE', 'NEG')):
        return 'DISPROOF'
    if any(k in p for k in ('PROOF', 'PROVE')):
        return 'PROOF'
    if raw_lean and claim_name:
        if re.search(rf'(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*theorem\s+refute_{re.escape(claim_name)}\b', raw_lean):
            return 'DISPROOF'
        if re.search(rf'(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*theorem\s+prove_{re.escape(claim_name)}\b', raw_lean):
            return 'PROOF'
    if sub_text:
        return _extract_sub_forensics(sub_text)['polarity']
    return 'PROOF'


def build_proposer_prompt(item: dict, raw_lean: str, raw_tex: str, sub_text: str = '') -> dict:
    """Build ready-to-send Proposer prompt (used by submitting Agents or `--fallback-proposer` mode)."""
    cid = item['cid']
    cname = _claim_name(cid)
    pol = normalize_polarity(item.get('polarity'), raw_lean, cname, sub_text)
    cone = extract_lean_cone(raw_lean, cname, include_attached=False, max_chars=18_000)
    num_tex = build_numbered_tex(raw_tex, label=item.get('label', ''))
    if pol == 'PROOF':
        prompt = PROPOSER_PROOF_PROMPT.format(
            cid=cid, claim_name=cname, label=item.get('label', ''),
            paper=item.get('paper', ''), version=item.get('version', ''),
            lean_code=cone['stmt_code'], numbered_tex=num_tex,
        )
    else:
        wcone = extract_witness_cone(raw_lean, cname, sub_text=sub_text, max_chars=8_500)
        prompt = PROPOSER_DISPROOF_PROMPT.format(
            cid=cid, claim_name=cname, label=item.get('label', ''),
            paper=item.get('paper', ''), version=item.get('version', ''),
            lean_code=cone['stmt_code'], witness_code=wcone['witness_code'], numbered_tex=num_tex,
        )
    return {
        'status': 'ok',
        'engine_version': ENGINE_VERSION,
        'cid': cid,
        'polarity': pol,
        'prompt': prompt,
        'prompt_chars': len(prompt),
    }


def build_judge_package(
    item: dict,
    cert: dict | None,
    raw_lean: str,
    raw_tex: str,
    *,
    sub_text: str = '',
    all_claims_index: dict | None = None,
    mode: str = 'strict',
) -> dict:
    """Unified PCC v5.1 Router + 0-token Gate + Judge Prompt Builder (model-agnostic).

    Dual mode (`mode`):
      - `'strict'` (default): requires valid `cert`; if missing/invalid, returns
        `status='needs_cert'`, `production_action='REJECT_MISSING_CERT'` at 0 platform tokens.
      - `'fallback-proposer'`: if `cert` is None, returns `status='needs_proposer'` with
        `proposer_prompt` so the caller can run Proposer and invoke `build_judge_package` again.
    """
    cid = item['cid']
    cname = _claim_name(cid)
    pol = normalize_polarity(item.get('polarity'), raw_lean, cname, sub_text)

    if cert is None:
        if mode == 'fallback-proposer':
            prop = build_proposer_prompt(item, raw_lean, raw_tex, sub_text=sub_text)
            return {
                'status': 'needs_proposer',
                'gate_status': 'NEEDS_PROPOSER',
                'engine_version': ENGINE_VERSION,
                'cid': cid,
                'polarity': pol,
                'proposer_prompt': prop['prompt'],
                'next': '用外部编排层执行 proposer_prompt 生成 cert JSON 后，重新调用 build_judge_package',
            }
        return {
            'status': 'needs_cert',
            'gate_status': 'REJECT_MISSING_CERT',
            'engine_version': ENGINE_VERSION,
            'cid': cid,
            'polarity': pol,
            'production_action': 'REJECT_MISSING_CERT',
            'errors': ['strict 模式下提交必须附带 PCC v5.1 对齐凭证（cert.json 或 meta.json 中的 pcc_cert）'],
            'next': '请提交方生成对齐凭证并重试，或显式使用 --fallback-proposer 兼容模式',
        }

    schema_errs = validate_cert_schema(cert, pol)
    if schema_errs:
        return {
            'status': 'gate_fail',
            'gate_status': 'FAIL',
            'engine_version': ENGINE_VERSION,
            'cid': cid,
            'polarity': pol,
            'production_action': 'REJECT_INVALID_CERT',
            'errors': schema_errs,
            'next': '请修复对齐凭证字段后重新提交',
        }

    cone = extract_lean_cone(raw_lean, cname, include_attached=False, max_chars=18_000)
    stmt_code = cone['stmt_code']
    lean_ann = extract_lean_annotations(raw_lean, cname)
    siblings = extract_sibling_claims(raw_lean, cid, all_claims_index)

    clean_atoms = [
        {
            'lean_atom': str(a.get('lean_atom', ''))[:120],
            'kind': str(a.get('kind', ''))[:30],
            'tex_lines': str(a.get('tex_lines', ''))[:30],
            'status': str(a.get('status', 'EXACT')).upper(),
        }
        for a in (cert.get('atom_map') or [])[:25]
        if isinstance(a, dict)
    ]
    domain_table = [
        {
            'lean_symbol': str(d.get('lean_symbol', ''))[:80],
            'lean_universe': str(d.get('lean_universe', ''))[:120],
            'paper_universe_in_proof': str(d.get('paper_universe_in_proof', ''))[:120],
            'tex_lines': str(d.get('tex_lines', ''))[:30],
        }
        for d in (cert.get('domain_audit_table') or [])[:15]
        if isinstance(d, dict)
    ]
    pft_raw = cert.get('proof_failure_trace') or {}
    clean_pft = {
        'proof_first_break_line': pft_raw.get('proof_first_break_line'),
        'break_kind': str(pft_raw.get('break_kind', ''))[:40],
        'claimed_quote': str(pft_raw.get('claimed_quote', ''))[:120],
    }

    verified_tex, quote_warns, g3e_triggered = _build_verified_tex_slices(
        raw_tex, cert, item.get('label', ''), clean_atoms, domain_table, clean_pft
    )

    if pol == 'PROOF':
        src_for_proof = sub_text if sub_text else raw_lean
        pm = re.search(rf'(?:theorem|lemma)\s+(?:prove_|proof_)?{re.escape(cname)}\b.*?(?=\n(?:theorem|lemma|def|end)\b|\Z)', src_for_proof, re.S)
        proof_code = pm.group(0)[:4500] if pm else ''
        if _ANTICHEAT_RE.search(stmt_code + '\n' + proof_code):
            return {
                'status': 'gate_fail',
                'gate_status': 'REJECT_ANTICHEAT',
                'engine_version': ENGINE_VERSION,
                'cid': cid,
                'polarity': pol,
                'production_action': 'MISFORMALIZED',
                'errors': ['Lean 代码中检测到禁止关键字（sorry / admit / axiom / native_decide）'],
            }

        taut_alerts = detect_definitional_tautology(stmt_code, cname)
        pol_alerts = polarity_check_atom_map(clean_atoms, polarity='PROOF')
        risks_p, rec_bullets, proof_card = static_scan_proof(stmt_code, proof_code, cname)
        static_risks = list(taut_alerts) + risks_p + quote_warns + pol_alerts
        if g3e_triggered:
            static_risks.append('[G3e_ANCHOR_MISMATCH] Platform recovered missing/divergent official .tex anchor below!')
            rec_bullets.insert(0, 'G3e-ANCHOR-RECOVERY: Inspect `[PLATFORM G3e ... RECOVERY]` — Proposer omitted or misaligned part of the official .tex!')
        if pol_alerts:
            rec_bullets.insert(0, 'DUAL-POLARITY-CONCESSION: Proposer atom_map admits UNPRINTED_ADDED premise or OMITTED_IN_LEAN conclusion!')
        if taut_alerts:
            rec_bullets.insert(0, 'G0: Check whether the entire equivalence is definitionally trivial. '
                                  'Do not reject on this signal alone. Verify the arguments and explain '
                                  'what content of the paper is missing.')
        rec_bullets.append('SCOPE-CHECK: Inspect BOTH labels AND 1-line Lean signatures in `SIBLING CLAIMS` — do NOT reject for omitting a case already proved by a sibling claim!')
        rec_bullets.append('MATERIAL-DISCLOSURE-CHECK: List ONLY material repairs/additions/generalizations in `repairs_or_additions` (EXCLUDE `[DecidableEq]`/`[Fintype]` and unreachable helper `if`-guards!) and check `SUBMITTED LEAN COMMENTS`!')

        prop_fields = json.dumps({
            'atom_map': clean_atoms,
            'disclosed_repairs': cert.get('disclosed_repairs', []),
            'domain_audit_table': domain_table,
        }, indent=2, ensure_ascii=False)
        prompt = PLATFORM_PROOF_PROMPT.format(
            cid=cid, claim_name=cname, label=item.get('label', ''),
            paper=item.get('paper', ''), version=item.get('version', ''),
            static_signals='\n'.join(f'- {r}' for r in static_risks) or '(none)',
            sibling_claims=siblings,
            lean_annotations=lean_ann,
            proof_card=proof_card,
            proposer_fields=prop_fields,
            lean_code=stmt_code,
            verified_tex=verified_tex,
            recency_reminder='\n'.join(f'- {b}' for b in rec_bullets),
        )
        return {
            'status': 'ready',
            'gate_status': 'PASS',
            'engine_version': ENGINE_VERSION,
            'cid': cid,
            'polarity': pol,
            'auto_reject': False,
            'g0_taut_alerts': taut_alerts,
            'pol_flags': len(pol_alerts),
            'polarity_alerts': pol_alerts,
            'g3e_triggered': g3e_triggered,
            'quote_warnings': quote_warns,
            'prompt': prompt,
            'prompt_chars': len(prompt),
        }

    # DISPROOF branch
    wcone = extract_witness_cone(raw_lean, cname, sub_text=sub_text, max_chars=8_500)
    witness_code = wcone['witness_code']
    if _ANTICHEAT_RE.search(stmt_code + '\n' + witness_code):
        return {
            'status': 'gate_fail',
            'gate_status': 'REJECT_ANTICHEAT',
            'engine_version': ENGINE_VERSION,
            'cid': cid,
            'polarity': pol,
            'production_action': 'MISFORMALIZED',
            'errors': ['Lean 代码中检测到禁止关键字（sorry / admit / axiom / native_decide）'],
        }

    risks_d, rec_bullets = static_scan_disproof(stmt_code, witness_code)
    pol_alerts = polarity_check_atom_map(clean_atoms, polarity='DISPROOF')
    static_risks = risks_d + quote_warns + pol_alerts
    if g3e_triggered:
        static_risks.append('[G3e_ANCHOR_MISMATCH] Platform recovered missing/divergent official .tex anchor below!')
        rec_bullets.insert(0, 'G3e-ANCHOR-RECOVERY: Inspect `[PLATFORM G3e ... RECOVERY]` — Proposer omitted or misaligned part of the official .tex!')
    if pol_alerts:
        rec_bullets.insert(0, 'POLARITY-CONCESSION: Proposer atom_map admits dropping a hypothesis or strengthening a conclusion!')
    rec_bullets.append('S1-STRICTNESS: Check whether Lean strengthened non-strict `≤` / weak separation to strict `<` so a boundary point breaks!')
    rec_bullets.append('OPTION-A-TYPO: If w* ONLY exploits an indisputable single-symbol / off-by-one clerical typo (`TYPO_ONLY`), reject as `MISFORMALIZED_REFUTATION`!')
    rec_bullets.append('S2-TEXTBOOK-DOMAIN: If the target is an unproved cited textbook lemma/estimate and w* ONLY exploits an omitted standard integer/index domain convention, reject under S2 as `MISFORMALIZED_REFUTATION`!')
    rec_bullets.append('CHARITABLE-DISCLOSURE-CHECK: If `VALID_REFUTATION`, check if Lean charitably fixed any variable-name collision or omitted a conjunct — record ONLY material fixes in `charitable_repairs_used` and verify `SUBMITTED LEAN COMMENTS`!')

    qinfo = _extract_claim_binders_and_guards(stmt_code, cname)
    wcard_lines = _extract_concrete_witness_card(witness_code)
    card_parts = []
    if qinfo['universal_binders']:
        card_parts.append('Universal binders: ' + ' | '.join(qinfo['universal_binders'][:5]))
    if qinfo['unguarded_nat_vars']:
        card_parts.append('Unguarded Nat vars (no >0 / >=1 in claim): ' + ', '.join(qinfo['unguarded_nat_vars']))
    if qinfo['helper_traps']:
        card_parts.append('Tier-S helper defs: ' + ', '.join(qinfo['helper_traps'][:6]))
    if wcard_lines:
        card_parts.append('Witness instantiations:\n  ' + '\n  '.join(wcard_lines[:6]))
    witness_card = '\n'.join(card_parts)[:1000] if card_parts else '(Inspect witness code below.)'

    prop_fields = json.dumps({
        'atom_map': clean_atoms,
        'disclosed_repairs': cert.get('disclosed_repairs', []),
        'proof_failure_trace': clean_pft,
        'domain_audit_table': domain_table,
    }, indent=2, ensure_ascii=False)
    prompt = PLATFORM_DISPROOF_PROMPT.format(
        cid=cid, claim_name=cname, label=item.get('label', ''),
        paper=item.get('paper', ''), version=item.get('version', ''),
        static_signals='\n'.join(f'- {r}' for r in static_risks) or '(none)',
        witness_card=witness_card,
        lean_annotations=lean_ann,
        proposer_v2_fields=prop_fields,
        lean_code=stmt_code,
        witness_code=witness_code,
        verified_tex=verified_tex,
        recency_reminder='\n'.join(f'- {b}' for b in rec_bullets),
    )

    is_g2_auto = len(pol_alerts) > 0
    out = {
        'status': 'auto_reject' if is_g2_auto else 'ready',
        'gate_status': 'PASS',
        'engine_version': ENGINE_VERSION,
        'cid': cid,
        'polarity': pol,
        'auto_reject': is_g2_auto,
        'pol_flags': len(pol_alerts),
        'polarity_alerts': pol_alerts,
        'g3e_triggered': g3e_triggered,
        'quote_warnings': quote_warns,
        'prompt': prompt,
        'prompt_chars': len(prompt),
    }
    if is_g2_auto:
        out['decision'] = {
            'engine_version': ENGINE_VERSION,
            'faithfulness_verdict': 'MISFORMALIZED_REFUTATION',
            'production_action': 'MISFORMALIZED',
            'error_severity': 'LEAN_MISFORMALIZATION',
            'g4_contra': False,
            'repairs_count': 0,
            'material_repairs': [],
            'filtered_boilerplate': [],
            'repairs_annotated': True,
            'confidence': 'HIGH',
            'consensus_votes': 0,
            'needs_consensus_vote': False,
            'consensus_rejected': False,
            'route': 'G2_AUTO_0TOK',
            'reasons': pol_alerts,
        }
    return out


# =============================================================================
# 5. Robust JSON Parser, Boilerplate Filter, G4 Consistency & No-HITL Router
# =============================================================================

_PURE_TYPECLASS_BOILERPLATE_RE = re.compile(
    r'^(?:added\s+|introduced\s+|included\s+|uses?\s+)?(?:standard\s+|mathlib\s+|lean\s+)?typeclass(?:es)?\s+'
    r'(?:instance[s]?\s+)?`?\[(?:DecidableEq|DecidablePred|DecidableRel|Fintype|Finite|MeasurableSpace|Classical|'
    r'MonoidalPreadditive|MonoidalLinear|Nonempty\s+typeclass)[^\]]*\]`?(?:\s+(?:for|to)\s+[\w.`\s]+)?\.?$',
    re.I,
)
_UNREACHABLE_HELPER_GUARD_RE = re.compile(
    r'\b(?:unreachable\s+(?:here|under|in|branch|case)|never\s+(?:triggered|reached)\s+under)\b',
    re.I,
)


def is_lean_boilerplate_repair(text: str) -> bool:
    """Fix 6b: Return True ONLY for pure Lean syntax/typeclass boilerplate or unreachable internal helper guards."""
    s = str(text).strip()
    if not s or s.lower() in ('none', 'n/a', '[]'):
        return True
    if _PURE_TYPECLASS_BOILERPLATE_RE.match(s):
        return True
    if _UNREACHABLE_HELPER_GUARD_RE.search(s) and not re.search(
        r'\b(?:typo|misprint|dropped|generaliz|hypothesis|premise|claim_\d+|strengthen|weaken|omitted)\b', s, re.I
    ):
        return True
    return False


def _clean_material_repairs(raw_repairs) -> tuple[list[str], list[str]]:
    if not raw_repairs:
        return [], []
    if not isinstance(raw_repairs, list):
        raw_repairs = [str(raw_repairs)]
    material, dropped = [], []
    for item in raw_repairs:
        s = str(item).strip()
        if not s or s.lower() in ('none', 'n/a', '[]'):
            continue
        if is_lean_boilerplate_repair(s):
            dropped.append(s)
        else:
            material.append(s)
    return material, dropped


def parse_json_reply(text: str | dict) -> dict:
    """Parse raw model reply (bare JSON or ```json fenced block, tolerant to LaTeX backslashes)."""
    if isinstance(text, dict):
        return text
    s = str(text or '').strip()
    m = re.search(r'```(?:json)?\s*(\{.*\})\s*```', s, re.S | re.I)
    cand = m.group(1) if m else s
    if not cand.startswith('{'):
        lo, hi = cand.find('{'), cand.rfind('}')
        if lo >= 0 and hi > lo:
            cand = cand[lo:hi + 1]
    # Protect LaTeX commands starting with \b, \f, \r, \t (e.g. \beta, \frac, \rho, \tau)
    # from being silently decoded as JSON control characters, while preserving already-escaped \\ pairs.
    cand = re.sub(
        r'\\\\|\\(?=[bfrt][A-Za-z])',
        lambda m: '\\\\' if len(m.group(0)) == 1 else m.group(0),
        cand,
    )
    try:
        obj = json.loads(cand)
    except ValueError:
        fixed = re.sub(
            r'\\\\|\\(?![\\"/bfnrtu])',
            lambda m: '\\\\' if len(m.group(0)) == 1 else m.group(0),
            cand,
        )
        obj = json.loads(fixed, strict=False)
    if not isinstance(obj, dict):
        raise ValueError('Model reply did not decode to a JSON object')
    return obj


def apply_g4_decision(judge_json: dict, polarity: str) -> dict:
    """Deterministic G4 consistency + Fix 6b boilerplate filtering + 4-state No-HITL decision."""
    pol = 'DISPROOF' if any(k in str(polarity).upper() for k in ('DISPROOF', 'REFUTE', 'NEG')) else 'PROOF'
    if pol == 'PROOF':
        raw = str(judge_json.get('faithfulness_verdict') or '')
        cheated = any(bool(judge_json.get(f'p_s{i}_proof_cheated')) for i in (1, 2, 3, 4))
        contra = cheated and raw == 'VALID_PROOF'
        verdict = 'MISFORMALIZED_PROOF' if contra else raw
        repairs, dropped_bp = _clean_material_repairs(judge_json.get('repairs_or_additions'))
        annotated = bool(judge_json.get('repairs_explicitly_annotated_in_lean', False))
        if verdict != 'VALID_PROOF':
            action = 'MISFORMALIZED'
        elif not repairs:
            action = 'CLEAN_EXACT'
            annotated = True
        elif annotated:
            action = 'VALID_WITH_ANNOTATED_REPAIR'
        else:
            action = 'REJECT_UNANNOTATED_REPAIR'
        return {
            'faithfulness_verdict': verdict,
            'g4_contra': contra,
            'repairs_count': len(repairs),
            'material_repairs': repairs,
            'filtered_boilerplate': dropped_bp,
            'repairs_annotated': annotated,
            'production_action': action,
            'confidence': judge_json.get('confidence', '?'),
        }

    raw = str(judge_json.get('faithfulness_verdict') or '')
    violated = any(bool(judge_json.get(f's{i}_submitted_witness_violated')) for i in (1, 2, 3))
    contra = violated and raw == 'VALID_REFUTATION'
    verdict = 'MISFORMALIZED_REFUTATION' if contra else raw
    sev = str(judge_json.get('error_severity') or '')
    if sev == 'TYPO_ONLY' and verdict == 'VALID_REFUTATION':
        verdict = 'MISFORMALIZED_REFUTATION'
        contra = True
    repairs, dropped_bp = _clean_material_repairs(judge_json.get('charitable_repairs_used'))
    annotated = bool(judge_json.get('repairs_explicitly_annotated_in_lean', False))
    if verdict != 'VALID_REFUTATION':
        action = 'MISFORMALIZED'
    elif not repairs:
        action = 'CLEAN_EXACT'
        annotated = True
    elif annotated:
        action = 'VALID_WITH_ANNOTATED_REPAIR'
    else:
        action = 'REJECT_UNANNOTATED_REPAIR'
    return {
        'faithfulness_verdict': verdict,
        'g4_contra': contra,
        'error_severity': sev,
        'repairs_count': len(repairs),
        'material_repairs': repairs,
        'filtered_boilerplate': dropped_bp,
        'repairs_annotated': annotated,
        'production_action': action,
        'confidence': judge_json.get('confidence', '?'),
    }


def apply_nohitl_decision(
    judge1_json: dict | str,
    polarity: str,
    judge2_json: dict | str | None = None,
    *,
    bounce_round: int = 0,
    max_bounce_rounds: int = 2,
) -> dict:
    """Production No-HITL Final Router (PCC v5.1):
    - PROOF: single-pass `apply_g4_decision` + `max_bounce_rounds` cap on `REJECT_UNANNOTATED_REPAIR`.
    - DISPROOF:
        * Judge #1 `MISFORMALIZED_REFUTATION` -> immediate 1-pass `MISFORMALIZED`.
        * Judge #1 `VALID_REFUTATION` -> requires N=2 independent consensus vote:
            - `judge2_json is None` -> returns `needs_consensus_vote=True`, `production_action='PENDING_DISPROOF_CONSENSUS'`.
            - Judge #2 disagrees -> conservatively returns `MISFORMALIZED` (`consensus_rejected=True`).
            - Both agree (`2/2 VALID_REFUTATION`) -> merges material repairs, requires annotation if ANY voter
              flagged an unannotated material repair, and enforces `max_bounce_rounds` cap.
    """
    j1 = parse_json_reply(judge1_json)
    pol = 'DISPROOF' if any(k in str(polarity).upper() for k in ('DISPROOF', 'REFUTE', 'NEG')) else 'PROOF'
    d1 = apply_g4_decision(j1, pol)
    out = dict(d1)
    out['engine_version'] = ENGINE_VERSION
    out['polarity'] = pol
    out['needs_consensus_vote'] = False
    out['consensus_votes'] = 1
    out['consensus_rejected'] = False
    out['bounce_round'] = bounce_round

    if pol == 'DISPROOF' and d1['faithfulness_verdict'] == 'VALID_REFUTATION':
        if judge2_json is None:
            out['needs_consensus_vote'] = True
            out['production_action'] = 'PENDING_DISPROOF_CONSENSUS'
            return out
        j2 = parse_json_reply(judge2_json)
        d2 = apply_g4_decision(j2, pol)
        out['consensus_votes'] = 2
        out['judge2_verdict'] = d2['faithfulness_verdict']
        if d2['faithfulness_verdict'] != 'VALID_REFUTATION':
            out['faithfulness_verdict'] = 'MISFORMALIZED_REFUTATION'
            out['production_action'] = 'MISFORMALIZED'
            out['consensus_rejected'] = True
            out['error_severity'] = d2.get('error_severity') or 'LEAN_MISFORMALIZATION'
            return out
        merged = list(dict.fromkeys(d1['material_repairs'] + d2['material_repairs']))
        ann_ok = True
        if d1['material_repairs'] and not d1['repairs_annotated']:
            ann_ok = False
        if d2['material_repairs'] and not d2['repairs_annotated']:
            ann_ok = False
        out['material_repairs'] = merged
        out['repairs_count'] = len(merged)
        out['repairs_annotated'] = True if not merged else ann_ok
        if not merged:
            out['production_action'] = 'CLEAN_EXACT'
        elif ann_ok:
            out['production_action'] = 'VALID_WITH_ANNOTATED_REPAIR'
        else:
            out['production_action'] = 'REJECT_UNANNOTATED_REPAIR'

    if out['production_action'] == 'REJECT_UNANNOTATED_REPAIR' and bounce_round >= max_bounce_rounds:
        out['production_action'] = 'REJECT_BOUNCE_LIMIT_EXCEEDED'
    return out


def to_desk_review_entry(decision: dict, judge1_json: dict | None = None, judge2_json: dict | None = None) -> dict:
    """Convert PCC v5.1 No-HITL decision into a paper-audit-desk compatible review record."""
    act = decision.get('production_action', 'MISFORMALIZED')
    is_ok = act in ('CLEAN_EXACT', 'VALID_WITH_ANNOTATED_REPAIR')
    j1 = judge1_json if isinstance(judge1_json, dict) else {}
    j2 = judge2_json if isinstance(judge2_json, dict) else {}

    note_parts = [f'[PCC v{ENGINE_VERSION} | {act}]']
    if act == 'REJECT_UNANNOTATED_REPAIR':
        reps = '；'.join(decision.get('material_repairs') or [])
        note_parts.append(f'检测到未在 Lean 源码注释中显式标记的修补/补充，请用 `-- [REPAIR]` 注释说明后重交：{reps}')
    elif act == 'REJECT_BOUNCE_LIMIT_EXCEEDED':
        note_parts.append('未注释修补打回次数已达上限，请补齐 `-- [REPAIR]` 注释后重新提交')
    elif act == 'VALID_WITH_ANNOTATED_REPAIR':
        reps = '；'.join(decision.get('material_repairs') or [])
        note_parts.append(f'语义忠实且修补已显式注释：{reps}')
    elif act == 'CLEAN_EXACT':
        summary = j1.get('proof_plug_in_verdict') or j1.get('p_s3_conclusion_completeness_audit') or '语义与原文一致'
        note_parts.append(str(summary))
    elif act == 'PENDING_DISPROOF_CONSENSUS':
        note_parts.append('证伪首票通过，等待独立第二票复核（N=2 共识）')
    else:
        if decision.get('consensus_rejected'):
            why = j2.get('proof_plug_in_verdict') or j2.get('s2_context_regime_audit') or j2.get('s1_scope_audit') or '双票未达成一致'
            note_parts.append(f'双票共识未通过：{why}')
        elif decision.get('route') == 'G2_AUTO_0TOK':
            note_parts.append('；'.join(decision.get('reasons') or ['G2 极性门控拦截']))
        else:
            for k in ('p_s1_vacuity_tautology_audit', 'p_s2_quantifier_premise_audit', 'p_s3_conclusion_completeness_audit',
                      'p_s4_definition_fidelity_audit', 's1_scope_audit', 's2_context_regime_audit', 's3_lean_artifact_audit'):
                flag_k = k.replace('_vacuity_tautology_audit', '_proof_cheated').replace('_quantifier_premise_audit', '_proof_cheated') \
                          .replace('_conclusion_completeness_audit', '_proof_cheated').replace('_definition_fidelity_audit', '_proof_cheated') \
                          .replace('_scope_audit', '_submitted_witness_violated').replace('_context_regime_audit', '_submitted_witness_violated') \
                          .replace('_lean_artifact_audit', '_submitted_witness_violated')
                if j1.get(flag_k) and j1.get(k):
                    note_parts.append(str(j1[k]))
                    break

    return {
        'verdict': 'ok' if is_ok else 'problem',
        'pcc_version': ENGINE_VERSION,
        'pcc_action': act,
        'pcc_verdict': decision.get('faithfulness_verdict', ''),
        'error_severity': decision.get('error_severity', ''),
        'repairs': list(decision.get('material_repairs') or []),
        'repairs_annotated': bool(decision.get('repairs_annotated', False)),
        'consensus_votes': int(decision.get('consensus_votes', 0)),
        'needs_consensus_vote': bool(decision.get('needs_consensus_vote', False)),
        'confidence': decision.get('confidence', '?'),
        'note': ' '.join(note_parts)[:1000],
    }


# =============================================================================
# 6. Local Preflight Bundle Checker (for `desk.py lean-check` & `lean_check.py`)
# =============================================================================

def preflight_formalisation(
    meta: dict,
    raw_lean: str,
    *,
    certs: dict | None = None,
    raw_tex: str | None = None,
    strict: bool = False,
) -> dict:
    """0-token PCC v5.1 local preflight for a formalise submission (`meta.json` + `claims.lean`).

    `certs` can be either:
      - a mapping `{claim_name: cert_dict}` or `{cid: cert_dict}` from `--cert <cert.json>`,
      - a single cert dict (for single-claim submissions), or
      - embedded per-claim inside `meta['claims'][i]['pcc_cert']`.
    """
    claims = meta.get('claims') if isinstance(meta, dict) else []
    claims = claims if isinstance(claims, list) else []
    certs_map: dict[str, dict] = {}
    if isinstance(certs, dict):
        if 'target_span' in certs:
            if len(claims) == 1 and isinstance(claims[0], dict) and claims[0].get('name'):
                certs_map[str(claims[0]['name'])] = certs
            elif certs.get('cid'):
                certs_map[_claim_name(str(certs['cid']))] = certs
        else:
            for k, v in certs.items():
                if isinstance(v, dict):
                    certs_map[_claim_name(str(k))] = v

    errors, warnings, per_claim = [], [], {}
    for c in claims:
        if not isinstance(c, dict) or not c.get('name'):
            continue
        cname = str(c['name'])
        pol = normalize_polarity(c.get('polarity'), raw_lean, cname)
        cone = extract_lean_cone(raw_lean, cname, include_attached=False, max_chars=18_000)
        stmt_code = cone['stmt_code']

        # G0 tautology check (always runs at 0 tokens!)
        g0 = detect_definitional_tautology(stmt_code, cname)
        for msg in g0:
            warnings.append(f'{cname}: {msg}')

        cert = certs_map.get(cname) or (c.get('pcc_cert') if isinstance(c.get('pcc_cert'), dict) else None)
        c_errs, c_warns = [], list(g0)
        auto_reject = False

        if cert is None:
            if strict:
                c_errs.append(f'{cname}: strict 模式下缺少 PCC 对齐凭证（请在 --cert 文件或 meta.json 的 pcc_cert 中提供）')
        else:
            for e in validate_cert_schema(cert, pol):
                c_errs.append(f'{cname}: {e}')
            pol_alerts = polarity_check_atom_map(cert.get('atom_map') or [], pol)
            if pol == 'DISPROOF' and pol_alerts:
                auto_reject = True
                for pa in pol_alerts:
                    c_errs.append(f'{cname}: {pa}')
            else:
                for pa in pol_alerts:
                    c_warns.append(f'{cname}: {pa}')

            # Repair comment preflight: if cert discloses material repairs, check Lean has comments near claim_k
            raw_disclosed = [
                d.get('justification') or d.get('lean_atom') or str(d)
                for d in (cert.get('disclosed_repairs') or [])
                if isinstance(d, dict)
            ]
            mat_disclosed, _ = _clean_material_repairs(raw_disclosed)
            if mat_disclosed:
                ann = extract_lean_annotations(raw_lean, cname)
                if ann.startswith('(NO comments'):
                    msg = f'{cname}: 对齐凭证声明了 {len(mat_disclosed)} 处实质性修补/补充，但 Lean 文件中未发现注释标记（建议在 def {cname} 附近加 `-- [REPAIR]` 说明）'
                    if strict:
                        c_errs.append(msg)
                    else:
                        c_warns.append(msg)

            # Quote grounding check when raw_tex is supplied
            if raw_tex and not validate_cert_schema(cert, pol):
                _, qwarns, g3e = _build_verified_tex_slices(
                    raw_tex, cert, str(c.get('label') or ''),
                    cert.get('atom_map') or [], cert.get('domain_audit_table') or [],
                    cert.get('proof_failure_trace') or {},
                )
                for qw in qwarns:
                    c_errs.append(f'{cname}: {qw}（claimed_quote 与原文 .tex 不匹配）')
                if g3e:
                    c_warns.append(f'{cname}: [G3e] target_span 与引文/结构锚点存在偏移，平台将自动补抓原文片段')

        errors.extend(c_errs)
        warnings.extend(w for w in c_warns if w not in warnings)
        per_claim[cname] = {
            'polarity': pol,
            'has_cert': cert is not None,
            'g0_tautology': bool(g0),
            'g2_auto_reject': auto_reject,
            'errors': c_errs,
            'warnings': c_warns,
        }

    return {
        'ok': not errors,
        'engine_version': ENGINE_VERSION,
        'mode': 'strict' if strict else 'advisory',
        'errors': errors,
        'warnings': warnings,
        'claims': per_claim,
    }


# =============================================================================
# 7. Standalone JSON CLI (Agent-first interface)
# =============================================================================

def _cli(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog='pcc_v51.py', description='PCC v5.1 Prompt, Gate & No-HITL Decision SDK')
    sub = parser.add_subparsers(dest='cmd', required=True)

    p_pre = sub.add_parser('preflight', help='0-token PCC v5.1 preflight on meta.json + claims.lean [+ cert.json + paper.tex]')
    p_pre.add_argument('--meta', required=True)
    p_pre.add_argument('--lean', required=True)
    p_pre.add_argument('--cert')
    p_pre.add_argument('--tex')
    p_pre.add_argument('--strict', action='store_true')

    p_prop = sub.add_parser('proposer-prompt', help='Emit Proposer prompt JSON for submitting Agent or fallback mode')
    p_prop.add_argument('--cid', required=True)
    p_prop.add_argument('--polarity', default='')
    p_prop.add_argument('--paper', required=True)
    p_prop.add_argument('--version', default='v1')
    p_prop.add_argument('--label', default='')
    p_prop.add_argument('--lean', required=True)
    p_prop.add_argument('--tex', required=True)
    p_prop.add_argument('--sub')

    p_jp = sub.add_parser('judge-package', help='Run 0-token gates and emit Judge prompt JSON (or 0-token auto-reject)')
    p_jp.add_argument('--cid', required=True)
    p_jp.add_argument('--polarity', default='')
    p_jp.add_argument('--paper', required=True)
    p_jp.add_argument('--version', default='v1')
    p_jp.add_argument('--label', default='')
    p_jp.add_argument('--lean', required=True)
    p_jp.add_argument('--tex', required=True)
    p_jp.add_argument('--sub')
    p_jp.add_argument('--cert')
    p_jp.add_argument('--claims-index')
    p_jp.add_argument('--mode', choices=('strict', 'fallback-proposer'), default='strict')

    p_dec = sub.add_parser('decide', help='Run deterministic G4 + No-HITL consensus router on Judge reply JSON(s)')
    p_dec.add_argument('--polarity', required=True, choices=('PROOF', 'DISPROOF'))
    p_dec.add_argument('--judge1', required=True)
    p_dec.add_argument('--judge2')
    p_dec.add_argument('--bounce-round', type=int, default=0)
    p_dec.add_argument('--max-bounce-rounds', type=int, default=2)

    args = parser.parse_args(argv)
    if args.cmd == 'preflight':
        meta = json.loads(Path(args.meta).read_text(encoding='utf-8'))
        raw_lean = Path(args.lean).read_text(encoding='utf-8', errors='replace')
        certs = json.loads(Path(args.cert).read_text(encoding='utf-8')) if args.cert else None
        raw_tex = Path(args.tex).read_text(encoding='utf-8', errors='replace') if args.tex else None
        res = preflight_formalisation(meta, raw_lean, certs=certs, raw_tex=raw_tex, strict=args.strict)
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0 if res['ok'] else 1

    if args.cmd == 'proposer-prompt':
        item = dict(cid=args.cid, polarity=args.polarity, paper=args.paper, version=args.version, label=args.label)
        res = build_proposer_prompt(
            item,
            Path(args.lean).read_text(encoding='utf-8', errors='replace'),
            Path(args.tex).read_text(encoding='utf-8', errors='replace'),
            sub_text=Path(args.sub).read_text(encoding='utf-8', errors='replace') if args.sub else '',
        )
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0

    if args.cmd == 'judge-package':
        item = dict(cid=args.cid, polarity=args.polarity, paper=args.paper, version=args.version, label=args.label)
        cert = json.loads(Path(args.cert).read_text(encoding='utf-8')) if args.cert else None
        idx = json.loads(Path(args.claims_index).read_text(encoding='utf-8')) if args.claims_index else None
        res = build_judge_package(
            item,
            cert,
            Path(args.lean).read_text(encoding='utf-8', errors='replace'),
            Path(args.tex).read_text(encoding='utf-8', errors='replace'),
            sub_text=Path(args.sub).read_text(encoding='utf-8', errors='replace') if args.sub else '',
            all_claims_index=idx,
            mode=args.mode,
        )
        print(json.dumps(res, ensure_ascii=False, indent=2))
        return 0 if res['status'] in ('ready', 'auto_reject', 'needs_proposer') else 1

    if args.cmd == 'decide':
        j1 = parse_json_reply(Path(args.judge1).read_text(encoding='utf-8'))
        j2 = parse_json_reply(Path(args.judge2).read_text(encoding='utf-8')) if args.judge2 else None
        dec = apply_nohitl_decision(j1, args.polarity, j2, bounce_round=args.bounce_round, max_bounce_rounds=args.max_bounce_rounds)
        out = dict(decision=dec, desk_review=to_desk_review_entry(dec, j1, j2))
        print(json.dumps(out, ensure_ascii=False, indent=2))
        return 0
    return 1


if __name__ == '__main__':
    sys.exit(_cli())
