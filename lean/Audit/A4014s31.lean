import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4014s31

open PowerSeries

private noncomputable def cubicCoefficient (n : ℕ) : ℚ :=
  (Nat.factorial (3 * n) : ℚ) *
    coeff n (PowerSeries.mk (fun j : ℕ => (1 : ℚ) / (Nat.factorial (3 * j) : ℚ)))⁻¹

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, cubicCoefficient n = (z : ℚ) ∧ z ≡ (-1 : ℤ) ^ n [ZMOD 9]

end Audit.A4014s31
