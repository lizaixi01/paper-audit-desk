import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s11

open PowerSeries
open scoped BigOperators

private noncomputable def constantTaylor (n : ℕ) (f : PowerSeries ℂ) : ℂ :=
  coeff n f * (n.factorial : ℂ)

private noncomputable def centralQuantity (n k : ℕ) (a : ℂ) : ℂ :=
  constantTaylor n
    (PowerSeries.C (1 / (((2 * k).factorial : ℕ) : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k)

private noncomputable def firstQuantity (n k : ℕ) (a : ℂ) : ℂ :=
  constantTaylor n
    (PowerSeries.C (1 / (k.factorial : ℂ)) * (PowerSeries.C a * exp ℂ + 1) ^ k)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k : ℕ) (a : ℂ), a ≠ 0 →
    firstQuantity n (2 * k) a = a ^ k * ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℂ) * (k : ℂ) ^ (n - j) * centralQuantity j k a

end Audit.A3064s11
