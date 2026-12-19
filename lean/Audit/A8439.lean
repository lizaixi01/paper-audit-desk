import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8439

/-- 论文 Eq. (1)：Z_{3^n} 上的 Logistic 映射 f(x) = μx(x+1) mod 3^n。 -/
def logMap (μ n : ℕ) : ℕ → ℕ := fun x => μ * x * (x + 1) % 3 ^ n

/-- Property 5 (arXiv:2304.12193 第 5 页，latex label pro:F3n)：
对任意 x₀ ∈ Z_{3^n}，序列 S(x₀; μ, 3^n) 在 x₀ mod 3 = 0 时是周期的；
否则是最终周期的，前周期 m = 1（当 x₀ mod 3 = 2），m = 2（当 x₀ mod 3 = 1）。
其中 x_i 为 f 的 i 次迭代，周期指存在 L > 0 使对一切 m 都有 x_{m+L} = x_m，
前周期 m 指从下标 m 起尾部周期。原文对 μ、n 除 n ≥ 1、μ, x₀ ∈ Z_{3^n} 外无额外假设。 -/
def claim_1 : Prop :=
  ∀ n μ x₀ : ℕ, 1 ≤ n → μ < 3 ^ n → x₀ < 3 ^ n →
    ((x₀ % 3 = 0 → ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ,
        (logMap μ n)^[m + L] x₀ = (logMap μ n)^[m] x₀) ∧
     (x₀ % 3 = 2 → ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, 1 ≤ m →
        (logMap μ n)^[m + L] x₀ = (logMap μ n)^[m] x₀) ∧
     (x₀ % 3 = 1 → ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, 2 ≤ m →
        (logMap μ n)^[m + L] x₀ = (logMap μ n)^[m] x₀))

end Audit.A8439
