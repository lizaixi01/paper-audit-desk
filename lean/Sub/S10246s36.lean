import Mathlib
import Audit.A10246
import Audit.A10246s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s36

open Audit.A10246 Audit.A10246s36

private theorem chosen (x a b : ℝ) (hab : a ≤ b) :
    nearest x (Set.Icc a b) (proj x (Set.Icc a b)) := by
  have hex : ∃ y ∈ Set.Icc a b, ∀ z ∈ Set.Icc a b, dist y x ≤ dist z x := by
    obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
      (f := fun z : ℝ => dist z x) (continuous_id.dist continuous_const).continuousOn
    exact ⟨y,hy,fun z hz => h hz⟩
  unfold proj
  rw [dite_eq_left hex]
  exact ⟨hex.choose_spec.1,fun z hz => by
    simpa only [Real.dist_eq] using hex.choose_spec.2 z hz⟩

private theorem unique (x a b : ℝ) (_hab : a ≤ b) (u v : ℝ)
    (hu : nearest x (Set.Icc a b) u) (hv : nearest x (Set.Icc a b) v) : u = v := by
  have he := le_antisymm (hu.2 _ hv.1) (hv.2 _ hu.1)
  rcases le_total x a with hxa|hax
  · rw [abs_of_nonneg (sub_nonneg.mpr (hxa.trans hu.1.1)),
        abs_of_nonneg (sub_nonneg.mpr (hxa.trans hv.1.1))] at he
    linarith
  rcases le_total b x with hbx|hxb
  · rw [abs_of_nonpos (sub_nonpos.mpr (hu.1.2.trans hbx)),
        abs_of_nonpos (sub_nonpos.mpr (hv.1.2.trans hbx))] at he
    linarith
  have hu0 := hu.2 x ⟨hax,hxb⟩
  have hv0 := hv.2 x ⟨hax,hxb⟩
  simp at hu0 hv0
  exact (sub_eq_zero.mp hu0).trans (sub_eq_zero.mp hv0).symm

theorem solution : Audit.A10246.claim_36 ↔ Audit.A10246s36.claim_1 := by
  constructor
  · intro h x a b hab
    exact unique x a b hab _ _ (chosen x a b hab) (h x a b hab)
  · intro h x a b hab
    rw [← h x a b hab]
    exact chosen x a b hab

end Sub.S10246s36
