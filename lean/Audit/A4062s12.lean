import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s12

/-- 论文中的二次特征：0 处取 0；非零的平方取 1；非平方取 -1。 -/
def quadChar {K : Type} [Field K] [Fintype K] [DecidableEq K] (a : K) : ℤ :=
  if a = 0 then 0 else if ∃ r : K, r * r = a then 1 else -1

/-- 方程 (x+1)^d - c*x^d = b 在域 K 中的原像个数。 -/
def preimageCount {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d : ℕ) (b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => (x + 1) ^ d - c * x ^ d = b)).card

/-- c-微分谱的第 i 个权重：恰有 i 个原像的目标值 b 的个数。 -/
def spectralWeight {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (c : K) (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => preimageCount c d b = i)).card

/-- 曲线 y^2 = x(x-1)(x-c^2) 在 K 上的点数（含无穷远点）减去 |K|+1，即论文的 a^{(c)}。 -/
def pointTrace {K : Type} [Field K] [Fintype K] [DecidableEq K] (c : K) : ℤ :=
  ((Finset.univ.filter (fun pt : K × K =>
      pt.2 ^ 2 = pt.1 * (pt.1 - 1) * (pt.1 - c ^ 2))).card + 1 : ℤ)
    - ((Fintype.card K : ℤ) + 1)

/-- 论文中 c 不等于 0, 1, -1 且 eta(-1) = -1 的定理的第 (iii) 项：eta(1-c) = -1、eta(1+c) = 1 时的谱。 -/
def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    ∀ c : K, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      quadChar (-1 : K) = -1 → quadChar (1 - c) = -1 → quadChar (1 + c) = 1 →
      (spectralWeight c ((p ^ n + 1) / 2) 0 : ℚ) =
        (3 * (p : ℚ) ^ n + (pointTrace c : ℚ) + 3 + 4 * (quadChar (2 : K) : ℚ)) / 8 ∧
      (spectralWeight c ((p ^ n + 1) / 2) 1 : ℚ) =
        ((p : ℚ) ^ n - (pointTrace c : ℚ) + 1) / 4 ∧
      (spectralWeight c ((p ^ n + 1) / 2) 2 : ℚ) =
        (3 * (p : ℚ) ^ n + (pointTrace c : ℚ) - 5 - 4 * (quadChar (2 : K) : ℚ)) / 8

end Audit.A4062s12
