import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s5

def claim_1 : Prop :=
  ∃ c > 0, ∃ C > 0,
    ∀ (K : ℕ), ∀ (N μ R : ℝ),
      0 < N → 0 < μ → 0 < R →
      ∀ M : ℕ → ℝ,
        (∀ j, j < K → 0 < M j ∧ M j ≤ R * N ^ μ) →
        R * (K : ℝ) * N ^ (-μ) ≤ ∑ j ∈ Finset.range K, M j →
        ∃ J : Set ℕ,
          (∀ j, j ∈ J → j < K) ∧
          c * N ^ (-C * μ) * (K : ℝ) ≤ J.ncard ∧
          (∀ j, j ∈ J → c * N ^ (-C * μ) * R ≤ M j)

end Audit.A3490s5
