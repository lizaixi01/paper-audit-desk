import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5225s20

noncomputable def W (n : ℕ) : ℤ :=
  if 3 ∣ n then
    ((Nat.factorial n : ℚ) *
      PowerSeries.coeff (n / 3)
        ((PowerSeries.mk (fun k : ℕ => (1 : ℚ) / (Nat.factorial (3 * k) : ℚ)))⁻¹)).num
  else 0

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    W (9 * n + 3) =
      -(∑ k ∈ Finset.range (3 * n + 2),
        (Nat.choose (9 * n + 3) (3 * k) : ℤ) * W (3 * k))

end Audit.A5225s20
