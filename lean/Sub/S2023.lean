import Mathlib
import Audit.A1701

set_option autoImplicit false

namespace Sub.S2023

theorem solution : Audit.A1701.claim_2 := by
  intro α _ _ f hnn hmono hsub S T
  have hx : 0 ≤ f (S ∩ T) := hnn _
  have hleS : f (S ∩ T) ≤ f S := hmono _ _ Finset.inter_subset_left
  have hleT : f (S ∩ T) ≤ f T := hmono _ _ Finset.inter_subset_right
  have hsubST := hsub S T
  have hprod1 : 0 ≤ (f S - f (S ∩ T)) * (f T - f (S ∩ T)) :=
    mul_nonneg (sub_nonneg.mpr hleS) (sub_nonneg.mpr hleT)
  have hprod2 : 0 ≤ f (S ∩ T) * (f S + f T - f (S ∩ T) - f (S ∪ T)) :=
    mul_nonneg hx (by linarith [hsubST])
  nlinarith [hprod1, hprod2]

end Sub.S2023
