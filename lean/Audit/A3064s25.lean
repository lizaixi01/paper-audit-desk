import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s25

open PowerSeries
open scoped BigOperators

private noncomputable def constantTaylor (n : ℕ) (f : PowerSeries ℂ) : ℂ :=
  coeff n f * (n.factorial : ℂ)

private noncomputable def centralQuantity (n k : ℕ) (a : ℂ) : ℂ :=
  constantTaylor n
    (PowerSeries.C (1 / (((2 * k).factorial : ℕ) : ℂ)) *
      (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ) + 2) ^ k)

private noncomputable def eulerSecondKindNegative (n j : ℕ) (a : ℂ) : ℂ :=
  constantTaylor n
    (((PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1 : ℂ) (exp ℂ)) *
      PowerSeries.C (1 / 2 : ℂ)) ^ j)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n k : ℕ) (a : ℂ), a ≠ 0 →
    centralQuantity n k a = ((2 : ℂ) ^ k / ((2 * k).factorial : ℂ)) *
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℂ) * eulerSecondKindNegative n j a

end Audit.A3064s25
