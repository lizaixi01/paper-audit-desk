import Mathlib
import Audit.A1701

set_option autoImplicit false

namespace Sub.S2057

theorem solution : Audit.A1701.claim_1 := by
  intro α _ _ f hnn hmono hsub A B C
  have hp : 0 ≤ f (A ∩ C) := hnn _
  have hq : 0 ≤ f (B ∩ C) := hnn _
  have hle_a : f (A ∩ C) ≤ f A := hmono _ _ Finset.inter_subset_left
  have hle_b : f (B ∩ C) ≤ f B := hmono _ _ Finset.inter_subset_left
  have hle_cp : f (A ∩ C) ≤ f C := hmono _ _ Finset.inter_subset_right
  have hle_cq : f (B ∩ C) ≤ f C := hmono _ _ Finset.inter_subset_right
  have hsubAC := hsub A C
  have hsubBC := hsub B C
  have hprod1 : 0 ≤ (f A - f (A ∩ C)) * (f C - f (B ∩ C)) :=
    mul_nonneg (sub_nonneg.mpr hle_a) (sub_nonneg.mpr hle_cq)
  have hprod2 : 0 ≤ (f B - f (B ∩ C)) * (f C - f (A ∩ C)) :=
    mul_nonneg (sub_nonneg.mpr hle_b) (sub_nonneg.mpr hle_cp)
  have hprod3 : 0 ≤ f (A ∩ C) * (f B + f C - f (B ∩ C) - f (B ∪ C)) :=
    mul_nonneg hp (by linarith [hsubBC])
  have hprod4 : 0 ≤ f (B ∩ C) * (f A + f C - f (A ∩ C) - f (A ∪ C)) :=
    mul_nonneg hq (by linarith [hsubAC])
  nlinarith [hprod1, hprod2, hprod3, hprod4]

end Sub.S2057
