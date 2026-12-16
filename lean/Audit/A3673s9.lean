import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s9

def claim_1 : Prop :=
  ∀ (μ G : ℝ) (K R : ℕ) (x : ℕ → ℝ),
    0 < μ → 0 < G → 1 < K → 0 < R →
    ∃ c : ℝ, 0 < c ∧
      ∀ η : ℕ → ℝ,
        (∀ r : ℕ, 1 ≤ r → 0 < η r ∧ η r ≤ 1 / μ) →
        (∀ r : ℕ, 1 ≤ r →
          x r ≥ x (r - 1) * (1 - 2 * μ * η r) ^ K +
            (η r * G / 2) * ∑ τ ∈ Finset.range K, (1 - (1 - 2 * μ * η r) ^ τ)) →
        ∀ r : ℕ, 1 ≤ r → x r ≥ c * min (x 0) (G / (μ * (R : ℝ)))

end Audit.A3673s9
