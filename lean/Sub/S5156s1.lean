import Mathlib
import Audit.A5156
import Audit.A5156s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5156s1

-- Revalidation of the structural proof in Sub.S8238 originally submitted by manganese-ds.
private theorem supI_le_iff (s : Set Audit.A5156s1.UnitI) (b : Audit.A5156s1.UnitI) :
    Audit.A5156s1.supI s ≤ b ↔ ∀ r ∈ s, r ≤ b := by
  constructor
  · intro h r hr
    have hbdd : BddAbove (Subtype.val '' s) :=
      ⟨1, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
    exact Subtype.coe_le_coe.mp (le_trans (le_csSup hbdd (Set.mem_image_of_mem Subtype.val hr))
      (by simpa only [Audit.A5156s1.supI] using Subtype.coe_le_coe.mpr h))
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · show sSup (Subtype.val '' (∅ : Set Audit.A5156s1.UnitI)) ≤ b.1
      simp [b.2.1]
    · exact csSup_le ⟨x.1, Set.mem_image_of_mem Subtype.val hx⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

private theorem le_supI {s : Set Audit.A5156s1.UnitI} {r : Audit.A5156s1.UnitI} (hr : r ∈ s) :
    r ≤ Audit.A5156s1.supI s :=
  (supI_le_iff s (Audit.A5156s1.supI s)).mp le_rfl r hr

private theorem fSup_eq_peak (f : Audit.A5156.Fz) :
    Audit.A5156s1.fSup f = Audit.A5156.peak f := by
  apply le_antisymm
  · rw [Audit.A5156s1.fSup, supI_le_iff]
    rintro _ ⟨x, rfl⟩
    exact le_iSup f x
  · exact iSup_le fun x => le_supI ⟨x, rfl⟩

private theorem fL_eq_leftE (f : Audit.A5156.Fz) :
    Audit.A5156s1.fL f = Audit.A5156.leftE f := by
  funext x
  apply le_antisymm
  · rw [Audit.A5156s1.fL, supI_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact le_iSup_of_le y <| le_iSup_of_le hy le_rfl
  · exact iSup_le fun y => iSup_le fun hy => le_supI ⟨y, hy, rfl⟩

private theorem fR_eq_rightE (f : Audit.A5156.Fz) :
    Audit.A5156s1.fR f = Audit.A5156.rightE f := by
  funext x
  apply le_antisymm
  · rw [Audit.A5156s1.fR, supI_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact le_iSup_of_le y <| le_iSup_of_le hy le_rfl
  · exact iSup_le fun y => iSup_le fun hy => le_supI ⟨y, hy, rfl⟩

private theorem fMeet_eq_meetF (f g : Audit.A5156.Fz) :
    Audit.A5156s1.fMeet f g = Audit.A5156.meetF f g := by
  funext x
  apply le_antisymm
  · rw [Audit.A5156s1.fMeet, supI_le_iff]
    rintro _ ⟨y, z, hyz, rfl⟩
    have hyz' : y ⊓ z = x := by
      have hm : y ⊓ z = min y z := le_antisymm (le_min inf_le_left inf_le_right)
        (le_inf (min_le_left _ _) (min_le_right _ _))
      exact hm.trans hyz
    have hval : min (f y) (g z) ≤ f y ⊓ g z := le_inf (min_le_left _ _) (min_le_right _ _)
    exact hval.trans (le_iSup_of_le y <| le_iSup_of_le z <| le_iSup_of_le hyz' le_rfl)
  · refine iSup_le fun y => iSup_le fun z => iSup_le fun hyz => ?_
    have hyz' : min y z = x := by
      have hm : min y z = y ⊓ z := le_antisymm (le_inf (min_le_left _ _) (min_le_right _ _))
        (le_min inf_le_left inf_le_right)
      exact hm.trans hyz
    have hval : f y ⊓ g z ≤ min (f y) (g z) := le_min inf_le_left inf_le_right
    exact hval.trans (le_supI ⟨y, z, hyz', rfl⟩)

private theorem fJoin_eq_joinF (f g : Audit.A5156.Fz) :
    Audit.A5156s1.fJoin f g = Audit.A5156.joinF f g := by
  funext x
  apply le_antisymm
  · rw [Audit.A5156s1.fJoin, supI_le_iff]
    rintro _ ⟨y, z, hyz, rfl⟩
    have hyz' : y ⊔ z = x := by
      have hm : y ⊔ z = max y z := le_antisymm (sup_le (le_max_left _ _) (le_max_right _ _))
        (max_le le_sup_left le_sup_right)
      exact hm.trans hyz
    have hval : min (f y) (g z) ≤ f y ⊓ g z := le_inf (min_le_left _ _) (min_le_right _ _)
    exact hval.trans (le_iSup_of_le y <| le_iSup_of_le z <| le_iSup_of_le hyz' le_rfl)
  · refine iSup_le fun y => iSup_le fun z => iSup_le fun hyz => ?_
    have hyz' : max y z = x := by
      have hm : max y z = y ⊔ z := le_antisymm (max_le le_sup_left le_sup_right)
        (sup_le (le_max_left _ _) (le_max_right _ _))
      exact hm.trans hyz
    have hval : f y ⊓ g z ≤ min (f y) (g z) := le_min inf_le_left inf_le_right
    exact hval.trans (le_supI ⟨y, z, hyz', rfl⟩)

private theorem min_fn_eq_inf_fn (f g : Audit.A5156.Fz) :
    (fun x => min (f x) (g x)) = f ⊓ g := by
  funext x
  exact le_antisymm (le_inf (min_le_left _ _) (min_le_right _ _))
    (le_min inf_le_left inf_le_right)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5156.claim_1 ↔ Audit.A5156s1.claim_1 := by
  constructor
  · intro h f g
    obtain ⟨h1, h2, h3, h4, h5⟩ := h f g
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Audit.A5156s1.fSqLe, fMeet_eq_meetF, Audit.A5156.before,
        fR_eq_rightE, min_fn_eq_inf_fn] using h1
    · simpa only [Audit.A5156s1.fPrec, fJoin_eq_joinF, Audit.A5156.prior,
        fL_eq_leftE, min_fn_eq_inf_fn] using h2
    · simpa only [fL_eq_leftE, fR_eq_rightE] using h3
    · simpa only [fL_eq_leftE, fR_eq_rightE] using h4
    · simpa only [fL_eq_leftE, fR_eq_rightE, fSup_eq_peak] using
        (show Audit.A5156.rightE (Audit.A5156.leftE f) = (fun _ => Audit.A5156.peak f) ∧
              Audit.A5156.leftE (Audit.A5156.rightE f) = (fun _ => Audit.A5156.peak f)
          from ⟨h5.1.trans h5.2, h5.2⟩)
  · intro h f g
    obtain ⟨h1, h2, h3, h4, h5⟩ := h f g
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Audit.A5156s1.fSqLe, fMeet_eq_meetF, Audit.A5156.before,
        fR_eq_rightE, min_fn_eq_inf_fn] using h1
    · simpa only [Audit.A5156s1.fPrec, fJoin_eq_joinF, Audit.A5156.prior,
        fL_eq_leftE, min_fn_eq_inf_fn] using h2
    · simpa only [fL_eq_leftE, fR_eq_rightE] using h3
    · simpa only [fL_eq_leftE, fR_eq_rightE] using h4
    · have h5' : Audit.A5156.rightE (Audit.A5156.leftE f) = (fun _ => Audit.A5156.peak f) ∧
          Audit.A5156.leftE (Audit.A5156.rightE f) = (fun _ => Audit.A5156.peak f) := by
        simpa only [fL_eq_leftE, fR_eq_rightE, fSup_eq_peak] using h5
      exact ⟨h5'.1.trans h5'.2.symm, h5'.2⟩

end Sub.S5156s1
