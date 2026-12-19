import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5225s13

noncomputable def W (n : ℕ) : ℤ :=
  if 3 ∣ n then
    ((Nat.factorial n : ℚ) *
      PowerSeries.coeff (n / 3)
        ((PowerSeries.mk (fun k : ℕ => (1 : ℚ) / (Nat.factorial (3 * k) : ℚ)))⁻¹)).num
  else 0

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ),
    W (9 * n) ≡ (-1 : ℤ) ^ n [ZMOD (3 : ℤ) ^ 3] ∧
    W (9 * n + 3) = -((-1 : ℤ) ^ n) ∧
    W (9 * n + 6) ≡ -((-1 : ℤ) ^ n) * 8 [ZMOD (3 : ℤ) ^ 3]

end Audit.A5225s13
