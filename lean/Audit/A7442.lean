import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7442

open scoped BigOperators

noncomputable def poissonPMF (mu : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-mu) * mu ^ k / (Nat.factorial k : ℝ)

noncomputable def poissonTruncMean (mu : ℝ) (b : ℕ) : ℝ :=
  ∑' k : ℕ, poissonPMF mu k * ((min k b : ℕ) : ℝ)

noncomputable def gFn (b : ℕ) (s : ℝ) : ℝ :=
  max s 1 * poissonTruncMean ((b : ℝ) / s) b / (b : ℝ)

def claim_1 : Prop :=
  (∀ s : ℝ, 0 < s → ∀ b₁ b₂ : ℕ, 1 ≤ b₁ → b₁ ≤ b₂ → gFn b₁ s ≤ gFn b₂ s) ∧
  (∀ b : ℕ, 1 ≤ b → ∀ s : ℝ, 0 < s → gFn b 1 ≤ gFn b s) ∧
  (∀ b : ℕ, 1 ≤ b → ∀ s : ℝ, 0 < s → 1 - Real.exp (-1) ≤ gFn b s) ∧
  gFn 1 1 = 1 - Real.exp (-1) ∧
  (∀ eps : ℝ, 0 < eps → ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∀ b : ℕ, 1 ≤ b →
      1 - Real.exp (-(b : ℝ) * Real.log s * (1 - eps)) ≤ gFn b s) ∧
  (∀ b : ℕ, 1 < b → 1 - 1 / Real.sqrt (2 * Real.pi * ((b : ℝ) - 1)) ≤ gFn b 1) ∧
  (∀ b : ℕ, 1 ≤ b → ∀ s : ℝ, 0 < s → s < 1 →
      1 - Real.exp (-((b : ℝ) / (2 * s)) * (1 - s) ^ 2) ≤ gFn b s)

end Audit.A7442
