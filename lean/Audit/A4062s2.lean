import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s2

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

/-- 论文 Theorem 2.2：F(x) = x^d，d = (p^n+1)/2，c = -1 时的 c-微分谱。 -/
def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → Odd p → 1 ≤ n → Fintype.card K = p ^ n →
    (quadChar (-1 : K) = -1 →
      (spectralWeight (-1 : K) ((p ^ n + 1) / 2) 0 : ℚ) = (3 * (p : ℚ) ^ n - 5) / 4 ∧
      (spectralWeight (-1 : K) ((p ^ n + 1) / 2) 2 : ℚ) = ((p : ℚ) ^ n - 3) / 4 ∧
      spectralWeight (-1 : K) ((p ^ n + 1) / 2) ((p ^ n + 1) / 4) = 1 ∧
      spectralWeight (-1 : K) ((p ^ n + 1) / 2) ((p ^ n + 5) / 4) = 1) ∧
    (quadChar (-1 : K) = 1 →
      (spectralWeight (-1 : K) ((p ^ n + 1) / 2) 0 : ℚ) = ((p : ℚ) ^ n - 1) / 2 ∧
      (spectralWeight (-1 : K) ((p ^ n + 1) / 2) 1 : ℚ) = ((p : ℚ) ^ n - 3) / 2 ∧
      spectralWeight (-1 : K) ((p ^ n + 1) / 2) ((p ^ n + 3) / 4) = 2)

end Audit.A4062s2
