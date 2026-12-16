import Mathlib
import Audit.A5039
import Audit.A5039s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5133

lemma supRange_eq (f : Audit.A5039.Fz) :
    (Audit.A5039.peak f : ℝ) = Audit.A5039s2.supRange f := by
  unfold Audit.A5039.peak Audit.A5039s2.supRange
  have hne : {r : ℝ | ∃ x : Audit.A5039s2.UnitI, r = (f x : ℝ)}.Nonempty := ⟨(f Audit.A5039s2.zeroI : ℝ), Audit.A5039s2.zeroI, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : Audit.A5039s2.UnitI, r = (f x : ℝ)} := ⟨1, by rintro r ⟨x, rfl⟩; exact (f x).2.2⟩
  have hmem : sSup {r : ℝ | ∃ x : Audit.A5039s2.UnitI, r = (f x : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s2.sSup_mem_unitI hne (by rintro r ⟨x, rfl⟩; exact (f x).2)
  apply le_antisymm
  · change (⨆ t, f t) ≤ ⟨sSup {r : ℝ | ∃ x : Audit.A5039s2.UnitI, r = (f x : ℝ)}, hmem⟩
    exact iSup_le fun t => le_csSup hbdd ⟨t, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨x, rfl⟩
    exact le_iSup f x

lemma normalized_iff (f : Audit.A5039.Fz) :
    Audit.A5039.normalized f ↔ Audit.A5039s2.IsNormal f := by
  unfold Audit.A5039.normalized Audit.A5039s2.IsNormal
  rw [← supRange_eq f]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma fConvex_iff (f : Audit.A5039.Fz) :
    Audit.A5039.fConvex f ↔ Audit.A5039s2.IsConvex f := Iff.rfl

lemma good_iff (f : Audit.A5039.Fz) :
    Audit.A5039.good f ↔ Audit.A5039s2.InL f :=
  and_congr (normalized_iff f) (fConvex_iff f)

lemma leftE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.leftE f x = Audit.A5039s2.fL f x := by
  apply Subtype.ext
  unfold Audit.A5039.leftE Audit.A5039s2.fL
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s2.UnitI, y ≤ x ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s2.UnitI, y ≤ x ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : y ≤ x, f y) ≤ Audit.A5039s2.fL f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f x)

lemma rightE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.rightE f x = Audit.A5039s2.fR f x := by
  apply Subtype.ext
  unfold Audit.A5039.rightE Audit.A5039s2.fR
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s2.UnitI, x ≤ y ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s2.UnitI, x ≤ y ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y, f y) ≤ Audit.A5039s2.fR f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f x)

lemma leftE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.leftE f = Audit.A5039s2.fL f :=
  funext (leftE_eq f)

lemma rightE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.rightE f = Audit.A5039s2.fR f :=
  funext (rightE_eq f)

lemma meetF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.meetF f g = Audit.A5039s2.fuzzyMeet f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.meetF Audit.A5039.conv Audit.A5039s2.fuzzyMeet
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s2.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s2.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊓ z = x, f y ⊓ g z) ≤ Audit.A5039s2.fuzzyMeet f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g x)

lemma joinF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.joinF f g = Audit.A5039s2.fuzzyJoin f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.joinF Audit.A5039.conv Audit.A5039s2.fuzzyJoin
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s2.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s2.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊔ z = x, f y ⊓ g z) ≤ Audit.A5039s2.fuzzyJoin f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.joinF f g x)

theorem solution : Audit.A5039.claim_2 ↔ Audit.A5039s2.claim_1 := by
  constructor
  · intro h f g hf hg
    obtain ⟨h1, h2, h3, h4⟩ := h f g ((good_iff f).mpr hf) ((good_iff g).mpr hg)
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
    · have := congrArg Subtype.val (congrFun h1 x)
      rw [meetF_eq, leftE_eq, Pi.sup_apply, leftE_eq, leftE_eq] at this; exact this
    · have := congrArg Subtype.val (congrFun h2 x)
      rw [meetF_eq, rightE_eq, Pi.inf_apply, rightE_eq, rightE_eq] at this; exact this
    · have := congrArg Subtype.val (congrFun h3 x)
      rw [joinF_eq, leftE_eq, Pi.inf_apply, leftE_eq, leftE_eq] at this; exact this
    · have := congrArg Subtype.val (congrFun h4 x)
      rw [joinF_eq, rightE_eq, Pi.sup_apply, rightE_eq, rightE_eq] at this; exact this
  · intro h f g hf hg
    obtain ⟨h1, h2, h3, h4⟩ := h f g ((good_iff f).mp hf) ((good_iff g).mp hg)
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x; apply Subtype.ext
      rw [meetF_eq, leftE_eq, Pi.sup_apply, leftE_eq, leftE_eq]; exact h1 x
    · funext x; apply Subtype.ext
      rw [meetF_eq, rightE_eq, Pi.inf_apply, rightE_eq, rightE_eq]; exact h2 x
    · funext x; apply Subtype.ext
      rw [joinF_eq, leftE_eq, Pi.inf_apply, leftE_eq, leftE_eq]; exact h3 x
    · funext x; apply Subtype.ext
      rw [joinF_eq, rightE_eq, Pi.sup_apply, rightE_eq, rightE_eq]; exact h4 x

end Sub.S5133
