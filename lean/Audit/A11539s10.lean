import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539s10

-- 向量的欧氏范数平方
noncomputable def vecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (x j) ^ 2

-- 向量的欧氏范数
noncomputable def vecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq x)

-- [REPAIR] IMPLICIT_GUARD: 要求维度 d ≥ 1 以保证坐标最小值在非空有限集上良定义
noncomputable def vecMin {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) x

-- 定理四所设定的量化跨度参数 s_i = √2 ‖X_i‖_2
noncomputable def scaleVal {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt 2 * vecNorm x

-- 随机 k 级量化的第 r 个分箱端点 B_i(r)
noncomputable def binLevel {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (x : Fin d → ℝ) (r : ℕ) : ℝ :=
  vecMin hd x + ((r : ℝ) * scaleVal x) / ((k : ℝ) - 1)

-- [REPAIR] IMPLICIT_GUARD: 对零向量 s_i = 0 及右端点 X_i(j) = B_i(k-1) 补充退化分箱概率定义以避免除零与区间右开遗漏
noncomputable def coordBinProb {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (x : Fin d → ℝ)
    (j : Fin d) (r : Fin k) : ℝ :=
  if scaleVal x = 0 then
    if r.val = 0 then 1 else 0
  else if r.val + 1 = k ∧ binLevel hd k x (k - 1) ≤ x j then
    1
  else if r.val + 1 < k ∧ binLevel hd k x r.val ≤ x j ∧ x j < binLevel hd k x (r.val + 1) then
    (binLevel hd k x (r.val + 1) - x j) / (binLevel hd k x (r.val + 1) - binLevel hd k x r.val)
  else if 1 ≤ r.val ∧ binLevel hd k x (r.val - 1) ≤ x j ∧ x j < binLevel hd k x r.val then
    (x j - binLevel hd k x (r.val - 1)) / (binLevel hd k x r.val - binLevel hd k x (r.val - 1))
  else
    0

-- 单个客户端各坐标独立随机量化所得分箱向量的联合概率
noncomputable def vecBinProb {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (x : Fin d → ℝ)
    (q : Fin d → Fin k) : ℝ :=
  ∏ j : Fin d, coordBinProb hd k x j (q j)

-- 传输实数标量 s_i 与 X_i^min 的头部比特开销（引理一给出每个实数 3 log_2(dn) + 1 比特）
noncomputable def scalarHeaderBits (n d : ℕ) : ℝ :=
  2 * (3 * Real.logb 2 ((d : ℝ) * (n : ℝ)) + 1)

-- 变长编码方案 π_svk 中单个客户端的期望通信比特数
noncomputable def clientCostSvk {n d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (enc : Fin n → (Fin d → Fin k) → List Bool) (i : Fin n) (x : Fin d → ℝ) : ℝ :=
  scalarHeaderBits n d +
    ∑ q : Fin d → Fin k, vecBinProb hd k x q * ((enc i q).length : ℝ)

-- 变长编码方案 π_svk 中所有客户端的总期望通信比特数 C(π_svk, X^n)
noncomputable def totalCostSvk {n d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (enc : Fin n → (Fin d → Fin k) → List Bool) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, clientCostSvk hd k enc i (X i)

-- 无前缀二元编码条件，保证变长码字可唯一无损解码
def IsCodeFreeOfHead {α : Type} (c : α → List Bool) : Prop :=
  ∀ u v : α, (∃ tail : List Bool, c u ++ tail = c v) → u = v

-- [REPAIR] IMPLICIT_GUARD: 显式加入客户端数 n ≥ 1、维度 d ≥ 1（以及上下文中的 k > 2），并用 log(dn) + 1 表达正整数域上的 O(log(dn))
def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n d k : ℕ), 1 ≤ n → ∀ (hd : 1 ≤ d), 2 < k →
      ∃ (enc : Fin n → (Fin d → Fin k) → List Bool),
        (∀ i : Fin n, IsCodeFreeOfHead (enc i)) ∧
        ∀ (X : Fin n → Fin d → ℝ),
          totalCostSvk hd k enc X ≤
            (n : ℝ) *
              ((d : ℝ) *
                  (2 + Real.logb 2 ((((k : ℝ) - 1) ^ 2) / (2 * (d : ℝ)) + 5 / 4)) +
                (k : ℝ) *
                  Real.logb 2 ((((d : ℝ) + (k : ℝ)) * Real.exp 1) / (k : ℝ)) +
                C * (Real.log ((d : ℝ) * (n : ℝ)) + 1))

end Audit.A11539s10
