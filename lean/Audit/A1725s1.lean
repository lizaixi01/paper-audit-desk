import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1725s1

def claim_1 : Prop :=
  ∀ (p q : ℕ), 2 * q ≤ p * (p - 1) →
  let f : ℝ → ℝ := fun x => (x - 1) / 2 + Real.sqrt (2 * ↑q - ↑p * x + (1 + x)^2 / 4)
  AntitoneOn f (Set.Icc 0 (↑p - 1))

end Audit.A1725s1
