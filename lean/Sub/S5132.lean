import Mathlib
import Audit.A5039
import Audit.A5039s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5132

lemma supRange_eq (f : Audit.A5039.Fz) :
    (Audit.A5039.peak f : ℝ) = Audit.A5039s1.supRange f := by
  unfold Audit.A5039.peak Audit.A5039s1.supRange
  have hne : {r : ℝ | ∃ x : Audit.A5039s1.UnitI, r = (f x : ℝ)}.Nonempty := ⟨(f Audit.A5039s1.zeroI : ℝ), Audit.A5039s1.zeroI, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : Audit.A5039s1.UnitI, r = (f x : ℝ)} := ⟨1, by rintro r ⟨x, rfl⟩; exact (f x).2.2⟩
  have hmem : sSup {r : ℝ | ∃ x : Audit.A5039s1.UnitI, r = (f x : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s1.sSup_mem_unitI hne (by rintro r ⟨x, rfl⟩; exact (f x).2)
  apply le_antisymm
  · change (⨆ t, f t) ≤ ⟨sSup {r : ℝ | ∃ x : Audit.A5039s1.UnitI, r = (f x : ℝ)}, hmem⟩
    exact iSup_le fun t => le_csSup hbdd ⟨t, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨x, rfl⟩
    exact le_iSup f x

lemma normalized_iff (f : Audit.A5039.Fz) :
    Audit.A5039.normalized f ↔ Audit.A5039s1.IsNormal f := by
  unfold Audit.A5039.normalized Audit.A5039s1.IsNormal
  rw [← supRange_eq f]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma fConvex_iff (f : Audit.A5039.Fz) :
    Audit.A5039.fConvex f ↔ Audit.A5039s1.IsConvex f := Iff.rfl

lemma good_iff (f : Audit.A5039.Fz) :
    Audit.A5039.good f ↔ Audit.A5039s1.InL f :=
  and_congr (normalized_iff f) (fConvex_iff f)

lemma leftE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.leftE f x = Audit.A5039s1.fL f x := by
  apply Subtype.ext
  unfold Audit.A5039.leftE Audit.A5039s1.fL
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s1.UnitI, y ≤ x ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s1.UnitI, y ≤ x ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : y ≤ x, f y) ≤ Audit.A5039s1.fL f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f x)

lemma rightE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.rightE f x = Audit.A5039s1.fR f x := by
  apply Subtype.ext
  unfold Audit.A5039.rightE Audit.A5039s1.fR
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s1.UnitI, x ≤ y ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s1.UnitI, x ≤ y ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y, f y) ≤ Audit.A5039s1.fR f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f x)

lemma leftE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.leftE f = Audit.A5039s1.fL f :=
  funext (leftE_eq f)

lemma rightE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.rightE f = Audit.A5039s1.fR f :=
  funext (rightE_eq f)

lemma meetF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.meetF f g = Audit.A5039s1.fuzzyMeet f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.meetF Audit.A5039.conv Audit.A5039s1.fuzzyMeet
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s1.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s1.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊓ z = x, f y ⊓ g z) ≤ Audit.A5039s1.fuzzyMeet f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g x)

lemma joinF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.joinF f g = Audit.A5039s1.fuzzyJoin f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.joinF Audit.A5039.conv Audit.A5039s1.fuzzyJoin
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s1.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s1.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊔ z = x, f y ⊓ g z) ≤ Audit.A5039s1.fuzzyJoin f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.joinF f g x)

theorem solution : Audit.A5039.claim_1 ↔ Audit.A5039s1.claim_1 := by
  constructor
  · intro h f g
    obtain ⟨h1, ⟨h2a, h2b⟩, h3a, h3b, h4, h5, h6⟩ := h f g
    refine ⟨fun x => ?_, ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have := h1 x
      rw [Pi.inf_apply, leftE_eq, rightE_eq] at this
      exact this
    · rw [← leftE_fn_eq, ← leftE_fn_eq]; exact h2a
    · rw [← rightE_fn_eq, ← rightE_fn_eq]; exact h2b
    · rw [← rightE_eq, ← leftE_fn_eq, congrFun h3a x, supRange_eq]
    · rw [← leftE_eq, ← rightE_fn_eq, congrFun h3b x, supRange_eq]
    · unfold Audit.A5039s1.sqle
      rw [← meetF_eq]
      change Audit.A5039.before f g ↔ _
      rw [h4]
      constructor
      · intro ⟨ha, hb⟩ x
        exact ⟨by have := ha x; rw [Pi.inf_apply, rightE_eq] at this; exact this,
          by have := hb x; rw [rightE_eq] at this; exact this⟩
      · intro hp
        exact ⟨fun x => by rw [Pi.inf_apply, rightE_eq]; exact (hp x).1,
          fun x => by rw [rightE_eq]; exact (hp x).2⟩
    · unfold Audit.A5039s1.preceq
      rw [← joinF_eq]
      change Audit.A5039.prior f g ↔ _
      rw [h5]
      constructor
      · intro ⟨ha, hb⟩ x
        exact ⟨by have := ha x; rw [Pi.inf_apply, leftE_eq] at this; exact this,
          by have := hb x; rw [leftE_eq] at this; exact this⟩
      · intro hp
        exact ⟨fun x => by rw [Pi.inf_apply, leftE_eq]; exact (hp x).1,
          fun x => by rw [leftE_eq]; exact (hp x).2⟩
    · rw [← fConvex_iff, h6]
      constructor
      · intro hf x
        have := congrFun hf x
        rw [Pi.inf_apply, leftE_eq, rightE_eq] at this
        exact congrArg Subtype.val this
      · intro hf
        funext x
        apply Subtype.ext
        rw [Pi.inf_apply, leftE_eq, rightE_eq]
        exact hf x
  · intro h f g
    obtain ⟨h1, ⟨h2a, h2b⟩, h3, h4, h5, h6⟩ := h f g
    refine ⟨fun x => ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Pi.inf_apply, leftE_eq, rightE_eq]
      exact h1 x
    · rw [leftE_fn_eq, leftE_fn_eq]; exact h2a
    · rw [rightE_fn_eq, rightE_fn_eq]; exact h2b
    · funext x
      apply Subtype.ext
      rw [rightE_eq, leftE_fn_eq, supRange_eq]
      exact (h3 x).1
    · funext x
      apply Subtype.ext
      rw [leftE_eq, rightE_fn_eq, supRange_eq]
      exact (h3 x).2
    · unfold Audit.A5039.before
      rw [meetF_eq]
      change Audit.A5039s1.sqle f g ↔ _
      rw [h4]
      constructor
      · intro hp
        exact ⟨fun x => by rw [Pi.inf_apply, rightE_eq]; exact (hp x).1,
          fun x => by rw [rightE_eq]; exact (hp x).2⟩
      · intro ⟨ha, hb⟩ x
        exact ⟨by have := ha x; rw [Pi.inf_apply, rightE_eq] at this; exact this,
          by have := hb x; rw [rightE_eq] at this; exact this⟩
    · unfold Audit.A5039.prior
      rw [joinF_eq]
      change Audit.A5039s1.preceq f g ↔ _
      rw [h5]
      constructor
      · intro hp
        exact ⟨fun x => by rw [Pi.inf_apply, leftE_eq]; exact (hp x).1,
          fun x => by rw [leftE_eq]; exact (hp x).2⟩
      · intro ⟨ha, hb⟩ x
        exact ⟨by have := ha x; rw [Pi.inf_apply, leftE_eq] at this; exact this,
          by have := hb x; rw [leftE_eq] at this; exact this⟩
    · rw [fConvex_iff, h6]
      constructor
      · intro hf
        funext x
        apply Subtype.ext
        rw [Pi.inf_apply, leftE_eq, rightE_eq]
        exact hf x
      · intro hf x
        have := congrFun hf x
        rw [Pi.inf_apply, leftE_eq, rightE_eq] at this
        exact congrArg Subtype.val this

end Sub.S5132
