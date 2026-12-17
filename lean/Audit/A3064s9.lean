import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s9

open PowerSeries
open scoped BigOperators

private noncomputable def constantTaylor (n : ℕ) (f : PowerSeries ℂ) : ℂ :=
  coeff n f * (n.factorial : ℂ)

private noncomputable def centralQuantity (n k : ℕ) (a : ℂ) : ℂ :=
  constantTaylor n
    (PowerSeries.C (1 / (((2 * k).factorial : ℕ) : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k : ℕ) (a : ℂ), a ≠ 0 →
    centralQuantity n k a =
      (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) *
        ∑ l ∈ Finset.range (j + 1), (Nat.choose j l : ℂ) *
          (2 * (l : ℂ) - (j : ℂ)) ^ n * a ^ (2 * (l : ℤ) - (j : ℤ))) /
        ((2 * k).factorial : ℂ)

end Audit.A3064s9
