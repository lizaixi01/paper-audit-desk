import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10764s1

open scoped BigOperators

/-- 完全二部图 K_{a,b} 的独立集多项式 P_{K_{a,b}}(λ) = (1+λ)^a + (1+λ)^b - 1：
    独立集必完整落在二部图的某一侧，空集被两侧各计一次故减去 1。 -/
noncomputable def pK (a b : ℕ) (lam : ℝ) : ℝ := (1 + lam) ^ a + (1 + lam) ^ b - 1

/-- 论文原文 Section 5.1 中 fmax(ρ; λ) 的 displayed 递归（含 base case δ = -1 与
    δρδ = ΔρΔ 的重合情形）。ρ 为有限支撑非负有理序列，用 ℕ →₀ ℚ 表示；
    δ(ρ)、Δ(ρ) 分别为 ρ 的最小、最大非零索引，无非零索引时均为 -1（对应 support 为空）。
    这里把递归表示为「存在一个函数 F 满足该三分支方程」，不预先固定 F 的实现。 -/
def claim_1 : Prop :=
  ∃ F : (ℕ →₀ ℚ) → ℝ → ℝ,
    ∀ (ρ : ℕ →₀ ℚ) (lam : ℝ), (∀ i, 0 ≤ ρ i) → 0 < lam →
      F ρ lam =
        if h : ρ.support.Nonempty then
          let δ := ρ.support.min' h
          let Δ := ρ.support.max' h
          if (δ : ℚ) * ρ δ ≤ (Δ : ℚ) * ρ Δ then
            pK δ Δ lam ^ ((ρ δ : ℝ) / (Δ : ℝ)) *
              F (ρ - Finsupp.single δ (ρ δ) -
                   Finsupp.single Δ ((δ : ℚ) / (Δ : ℚ) * ρ δ)) lam
          else
            pK δ Δ lam ^ ((ρ Δ : ℝ) / (δ : ℝ)) *
              F (ρ - Finsupp.single δ ((Δ : ℚ) / (δ : ℚ) * ρ Δ) -
                   Finsupp.single Δ (ρ Δ)) lam
        else
          (2 : ℝ) ^ (ρ 0 : ℝ)

end Audit.A10764s1
