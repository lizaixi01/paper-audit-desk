import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s7

-- Lemma 4.8 fixes θ independently of A and gives the degree bound below.
-- Equation (4.1) uses L * √L for L^(3/2).
def claim_1 : Prop :=
  ∀ θ : ℝ, 0 < θ →
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ A : ℝ, A₀ ≤ A →
        ∀ L S k d : ℕ, 0 < L → 0 < S → 3 ≤ k →
          A * (L : ℝ) * Real.sqrt (L : ℝ) / (k : ℝ) ^ 2 + (L : ℝ) / (k : ℝ) ≤ (S : ℝ) →
          (d : ℝ) ≤ θ * (L : ℝ) ^ 2 / ((S : ℝ) * (k : ℝ) ^ 3) →
          (d : ℝ) ≤ (1 / 10000 : ℝ) * Real.sqrt (L : ℝ)

end Audit.A4888s7
