# PCC v5.1 形式化忠实度审计接入指南

本仓库已按“**仅输出 Prompt 与解析/终裁 SDK，模型调用由外部编排层发送**”的方式集成 **PCC v5.1**（Option A 语义蕴含 + 强制 `-- [REPAIR]` 修补注释审计 + 无人工自动终裁），核心代码位于 [tools/pcc_v51.py](../tools/pcc_v51.py)，纯 Python 标准库实现，零外部依赖，且不改变 [tools/ai_desk.py](../tools/ai_desk.py) 现有默认巡检路径。

---

## 1. 模块布局

| 文件 | 职责 |
|---|---|
| [tools/pcc_v51.py](../tools/pcc_v51.py) | 独立 SDK 与 JSON CLI：Lean 依赖锥与反例提取、0-token 门控（`G0/G1/G2_v3/G3d/G3e`）、Prompt 构造、JSON 容错解析、样板过滤、`G4` 一致性与 `DISPROOF` `N = 2` 共识终裁 |
| [tools/lean_check.py](../tools/lean_check.py) | 新增 `pcc_preflight(meta, src, certs=..., tex_text=..., strict=...)` 本地预检入口 |
| [tools/desk.py](../tools/desk.py) | `lean-check formalise` 新增可选参数 `--cert <cert.json>`、`--tex <paper.tex>`、`--pcc-strict`、`--fallback-proposer`（保持 `desk.py` 纯标准库） |
| [tools/ai_desk.py](../tools/ai_desk.py) | 新增模型无关适配函数 `pcc_prepare_claim`、`pcc_finalize_claim`、`pcc_review_claim` 及 CLI `pcc-prepare` / `pcc-decide` |
| [tools/test_pcc_v51.py](../tools/test_pcc_v51.py) | 全覆盖单元测试（含 `G0/G2_v3/G3e/G4`、双模式、样板过滤、配对 `-- [REPAIR]` 翻转、`N = 2` 共识、`desk.py` 与 `ai_desk.py` 钩子） |

---

## 2. 双模式策略（成本转嫁 vs 老格式兼容）

1. **默认 `strict` 模式（推荐，2:1 成本转嫁）**
   - 要求外部提交方在提交时附带对齐凭证（`cert.json` 或内嵌在 `meta.json` 每条命题的 `pcc_cert` 字段），并在 `.lean` 源码中用 `-- [REPAIR]` 注释显式标明所有实质性修补/补充（如非退化守卫、笔误修正、保守泛化）。
   - 缺少对齐凭证时，`build_judge_package(..., mode='strict')` 在 **0 platform tokens** 下直接返回 `status='needs_cert'`、`production_action='REJECT_MISSING_CERT'`。
2. **`fallback-proposer` 兼容模式**
   - 对未附带 `cert.json` 的历史提交或过渡期提交，传入 `mode='fallback-proposer'` 后，SDK 返回 `status='needs_proposer'` 与现成的 `proposer_prompt`，外部编排层调用一次模型生成凭证后再进入门控与 Judge。

---

## 3. 提交方本地 0-token 预检（`desk.py`）

```bash
# 仅对含 pcc_cert / --cert 的提交跑 0-token PCC v5.1 预检（严格要求对齐凭证与修补注释）
python3 tools/desk.py lean-check formalise meta.json claims.lean \
  --cert cert.json --tex paper.tex --pcc-strict --json

# 独立运行 pcc_v51 预检或生成提交方 Proposer Prompt
python3 tools/pcc_v51.py preflight --meta meta.json --lean claims.lean --cert cert.json --tex paper.tex --strict
python3 tools/pcc_v51.py proposer-prompt --cid A1.claim_1 --paper 2501.00001 --version v1 \
  --label "Theorem 1" --lean claims.lean --tex paper.tex
```

---

## 4. 平台侧外部模型编排接入示例（接入 Gemini Helium Medium）

外部编排层只需提供任意 `call_helium(prompt: str) -> str` 函数即可，SDK 负责全部门控、Prompt 构造与无人工终裁：

```python
import sys
from pathlib import Path
sys.path.insert(0, str(Path('tools').resolve()))
import ai_desk, lean_desk

state = lean_desk.state()

# 方式 A：完全手动编排（显式拿到 prompt、自己发模型、再回传解析终裁）
pkg = ai_desk.pcc_prepare_claim(state, 'A123.claim_1', cert=submitted_cert, mode='strict')
if pkg['status'] == 'auto_reject':
    final = pkg['decision']          # G2_v3 0-token 直接拦截，无需调模型
elif pkg['status'] == 'needs_cert':
    final = pkg                      # strict 模式缺凭证，0-token 打回
elif pkg['status'] == 'ready':
    reply1 = call_helium(pkg['prompt'])
    out = ai_desk.pcc_finalize_claim(pkg['polarity'], reply1, bounce_round=0)
    if out['decision']['needs_consensus_vote']:
        # 仅当 DISPROOF 首票判 VALID_REFUTATION 时触发第 2 次独立投票（N = 2 共识）
        reply2 = call_helium(pkg['prompt'])
        out = ai_desk.pcc_finalize_claim(pkg['polarity'], reply1, reply2, bounce_round=0)
    desk_entry = out['desk_review']  # 直接映射为 verdict='ok'|'problem' + pcc_action + repairs

# 方式 B：传入回调，一条调用完成双模式 + N = 2 共识
out = ai_desk.pcc_review_claim(
    state, 'A123.claim_1',
    cert=submitted_cert,             # None 时配合 mode='fallback-proposer' 自动补跑 Proposer
    ask=call_helium,
    peer_ask=call_helium_independent,
    mode='strict',
    bounce_round=0,
)
```

### 无人工终裁动作表（`production_action`）

| `production_action` | `desk_review.verdict` | 含义与后续动作 |
|---|---|---|
| `CLEAN_EXACT` | `ok` | 语义忠实且无实质修补，自动通过 |
| `VALID_WITH_ANNOTATED_REPAIR` | `ok` | 语义忠实，实质修补均已在 `.lean` 注释中显式标明，自动通过并展示修补注记 |
| `REJECT_UNANNOTATED_REPAIR` | `problem` | 语义有效但存在未在 `.lean` 注释中标明的实质修补，自动打回提交方补 `-- [REPAIR]`（最多 2 轮） |
| `REJECT_BOUNCE_LIMIT_EXCEEDED` | `problem` | 未注释修补打回已达上限（默认 `max_bounce_rounds = 2`），终止重试 |
| `MISFORMALIZED` | `problem` | 形式化失真、实质作弊、`TYPO_ONLY` 证伪、`G2_v3` 极性违规或 `DISPROOF` 双票分歧保守拒收 |
| `PENDING_DISPROOF_CONSENSUS` | `problem`（中间态） | 证伪首票通过，等待独立第二票复核后终裁 |
