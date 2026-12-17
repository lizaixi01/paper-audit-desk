import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s11

def claim_1 : Prop :=
  ∀ q m v : ℕ, 2 ≤ q → 2 ≤ m → v ≤ m →
    q ^ (v + 1) = q * (q ^ m / q ^ (m - v)) ∧
    q * (q ^ m / q ^ (m - v)) =
      q * (⌊(q ^ m : ℚ) / (q ^ (m - v) : ℚ)⌋₊)

end Audit.A3351s11
