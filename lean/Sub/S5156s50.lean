import Mathlib
import Audit.A5156
import Audit.A5156s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5156s50

-- Revalidation of the structural proof in Sub.S8239 originally submitted by manganese-ds.
private theorem supI_le_iff (s : Set Audit.A5156s50.UnitI) (b : Audit.A5156s50.UnitI) :
    Audit.A5156s50.supI s ≤ b ↔ ∀ r ∈ s, r ≤ b := by
  constructor
  · intro h r hr
    have hbdd : BddAbove (Subtype.val '' s) :=
      ⟨1, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
    exact Subtype.coe_le_coe.mp (le_trans (le_csSup hbdd (Set.mem_image_of_mem Subtype.val hr))
      (by simpa only [Audit.A5156s50.supI] using Subtype.coe_le_coe.mpr h))
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · show sSup (Subtype.val '' (∅ : Set Audit.A5156s50.UnitI)) ≤ b.1
      simp [b.2.1]
    · exact csSup_le ⟨x.1, Set.mem_image_of_mem Subtype.val hx⟩
        (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

private theorem le_supI {s : Set Audit.A5156s50.UnitI} {r : Audit.A5156s50.UnitI} (hr : r ∈ s) :
    r ≤ Audit.A5156s50.supI s :=
  (supI_le_iff s (Audit.A5156s50.supI s)).mp le_rfl r hr

private theorem fSup_eq_peak (f : Audit.A5156.Fz) :
    Audit.A5156s50.fSup f = Audit.A5156.peak f := by
  apply le_antisymm
  · rw [Audit.A5156s50.fSup, supI_le_iff]
    rintro _ ⟨x, rfl⟩
    exact le_iSup f x
  · exact iSup_le fun x => le_supI ⟨x, rfl⟩

private theorem inL_iff_good (f : Audit.A5156.Fz) :
    Audit.A5156s50.InL f ↔ Audit.A5156.good f := by
  constructor
  · rintro ⟨hn, hc⟩
    refine ⟨?_, ?_⟩
    · rw [Audit.A5156.normalized, ← fSup_eq_peak]
      exact hn
    · intro x y z hxy hyz
      have hmin : f x ⊓ f z ≤ min (f x) (f z) := le_min inf_le_left inf_le_right
      exact hmin.trans (hc x y z hxy hyz)
  · rintro ⟨hn, hc⟩
    refine ⟨?_, ?_⟩
    · rw [Audit.A5156s50.IsNormal, fSup_eq_peak]
      exact hn
    · intro x y z hxy hyz
      have hmin : min (f x) (f z) ≤ f x ⊓ f z := le_inf (min_le_left _ _) (min_le_right _ _)
      exact hmin.trans (hc x y z hxy hyz)

private theorem isTNorm_iff_valueNorm (S : Audit.A5156.BOp Audit.A5156.Pt) :
    Audit.A5156s50.IsTNorm S ↔ Audit.A5156.ValueNorm S := by
  constructor
  · rintro ⟨hc, ha, hl, _, hu⟩
    exact ⟨hc, ha, hl, fun x => (hu x).2⟩
  · intro h
    refine ⟨h.comm, h.assoc, h.inc, ?_, ?_⟩
    · intro x y₁ y₂ hy
      rw [h.comm x y₁, h.comm x y₂]
      exact h.inc y₁ y₂ x hy
    · intro x
      exact ⟨by rw [h.comm]; exact h.unit x, h.unit x⟩

private theorem convWedge_eq_conv (D S : Audit.A5156.BOp Audit.A5156.Pt) (f g : Audit.A5156.Fz) :
    Audit.A5156s50.convWedge S D f g = Audit.A5156.conv D S f g := by
  funext x
  apply le_antisymm
  · rw [Audit.A5156s50.convWedge, supI_le_iff]
    rintro _ ⟨y, z, hyz, rfl⟩
    exact le_iSup_of_le y <| le_iSup_of_le z <| le_iSup_of_le hyz le_rfl
  · exact iSup_le fun y => iSup_le fun z => iSup_le fun hyz => le_supI ⟨y, z, hyz, rfl⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5156.claim_50 ↔ Audit.A5156s50.claim_1 := by
  constructor
  · intro h S D hS hC hA
    refine h S D ((isTNorm_iff_valueNorm S).mp hS) hC ?_
    intro f g k hf hg hk
    simp only [← convWedge_eq_conv]
    exact hA f g k ((inL_iff_good f).mpr hf) ((inL_iff_good g).mpr hg) ((inL_iff_good k).mpr hk)
  · intro h S D hS hC hA
    refine h S D ((isTNorm_iff_valueNorm S).mpr hS) hC ?_
    intro f g k hf hg hk
    simp only [convWedge_eq_conv]
    exact hA f g k ((inL_iff_good f).mp hf) ((inL_iff_good g).mp hg) ((inL_iff_good k).mp hk)

end Sub.S5156s50
