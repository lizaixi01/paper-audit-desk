import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6051s1

def claim_1 : Prop :=
  ∀ (q n : ℕ), 2 ≤ q → 0 < n →
    ∀ (C : Finset (Fin n → Fin q)) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y →
        2 * ρ * n ≤ (hammingDist x y : ℝ)) →
      ∀ r : Fin n → Fin q, ∀ x ∈ C, ∀ y ∈ C,
        (hammingDist r x : ℝ) ≤ ρ * n →
        (hammingDist r y : ℝ) ≤ ρ * n → x = y

end Audit.A6051s1
