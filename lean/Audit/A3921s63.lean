import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3921s63

open scoped PowerSeries

noncomputable def cubicSeries : ℚ⟦X⟧ :=
  PowerSeries.mk (fun k => ((3 * k).factorial : ℚ)⁻¹)

noncomputable def exponentialSeries : ℂ⟦X⟧ :=
  PowerSeries.mk (fun k => (k.factorial : ℂ)⁻¹)

noncomputable def cubicEulerNumber (n : ℕ) : ℤ :=
  if n % 3 = 0 then
    (((3 * (n / 3)).factorial : ℚ) * PowerSeries.coeff (n / 3) cubicSeries⁻¹).num
  else 0

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, (cubicEulerNumber n : ℂ) =
    (n.factorial : ℂ) * PowerSeries.coeff n exponentialSeries⁻¹

end Audit.A3921s63
