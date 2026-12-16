import Mathlib
import Audit.A5039
import Audit.A5039s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5141

lemma supRange_eq (f : Audit.A5039.Fz) :
    (Audit.A5039.peak f : ℝ) = Audit.A5039s17.supRange f := by
  unfold Audit.A5039.peak Audit.A5039s17.supRange
  have hne : {r : ℝ | ∃ x : Audit.A5039s17.UnitI, r = (f x : ℝ)}.Nonempty := ⟨(f Audit.A5039s17.zeroI : ℝ), Audit.A5039s17.zeroI, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : Audit.A5039s17.UnitI, r = (f x : ℝ)} := ⟨1, by rintro r ⟨x, rfl⟩; exact (f x).2.2⟩
  have hmem : sSup {r : ℝ | ∃ x : Audit.A5039s17.UnitI, r = (f x : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s17.sSup_mem_unitI hne (by rintro r ⟨x, rfl⟩; exact (f x).2)
  apply le_antisymm
  · change (⨆ t, f t) ≤ ⟨sSup {r : ℝ | ∃ x : Audit.A5039s17.UnitI, r = (f x : ℝ)}, hmem⟩
    exact iSup_le fun t => le_csSup hbdd ⟨t, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨x, rfl⟩
    exact le_iSup f x

lemma normalized_iff (f : Audit.A5039.Fz) :
    Audit.A5039.normalized f ↔ Audit.A5039s17.IsNormal f := by
  unfold Audit.A5039.normalized Audit.A5039s17.IsNormal
  rw [← supRange_eq f]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma fConvex_iff (f : Audit.A5039.Fz) :
    Audit.A5039.fConvex f ↔ Audit.A5039s17.IsConvex f := Iff.rfl

lemma good_iff (f : Audit.A5039.Fz) :
    Audit.A5039.good f ↔ Audit.A5039s17.InL f :=
  and_congr (normalized_iff f) (fConvex_iff f)

lemma leftE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.leftE f x = Audit.A5039s17.fL f x := by
  apply Subtype.ext
  unfold Audit.A5039.leftE Audit.A5039s17.fL
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s17.UnitI, y ≤ x ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s17.UnitI, y ≤ x ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : y ≤ x, f y) ≤ Audit.A5039s17.fL f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f x)

lemma rightE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.rightE f x = Audit.A5039s17.fR f x := by
  apply Subtype.ext
  unfold Audit.A5039.rightE Audit.A5039s17.fR
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s17.UnitI, x ≤ y ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s17.UnitI, x ≤ y ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y, f y) ≤ Audit.A5039s17.fR f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f x)

lemma leftE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.leftE f = Audit.A5039s17.fL f :=
  funext (leftE_eq f)

lemma rightE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.rightE f = Audit.A5039s17.fR f :=
  funext (rightE_eq f)

lemma meetF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.meetF f g = Audit.A5039s17.fuzzyMeet f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.meetF Audit.A5039.conv Audit.A5039s17.fuzzyMeet
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s17.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s17.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊓ z = x, f y ⊓ g z) ≤ Audit.A5039s17.fuzzyMeet f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g x)

lemma joinF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.joinF f g = Audit.A5039s17.fuzzyJoin f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.joinF Audit.A5039.conv Audit.A5039s17.fuzzyJoin
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s17.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s17.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊔ z = x, f y ⊓ g z) ≤ Audit.A5039s17.fuzzyJoin f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.joinF f g x)

lemma oneF_eq : Audit.A5039.oneF = Audit.A5039s17.charOne := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.oneF Audit.A5039.atom Audit.A5039.band Audit.A5039s17.charOne
  by_cases hx : (x : ℝ) = 1
  · have hx' : x = ⊤ := Subtype.ext hx
    simp [hx', Audit.A5039s17.oneI]
  · have hx' : x ≠ ⊤ := fun h => hx (congrArg Subtype.val h)
    simp [hx, hx', Audit.A5039s17.zeroI]

lemma wipe_meet_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.wipe (Audit.A5039.meetF f g) = Audit.A5039s17.barwedge f g := by
  funext x
  unfold Audit.A5039.wipe Audit.A5039s17.barwedge
  rw [meetF_eq f g]
  by_cases hx : (x : ℝ) < 1
  · have hx' : x ≠ ⊤ := fun h => ne_of_lt hx (congrArg Subtype.val h)
    simp [hx, hx']
  · have hx' : x = ⊤ := Subtype.ext (le_antisymm x.2.2 (le_of_not_gt hx))
    simp [hx', Audit.A5039s17.zeroI]
    rfl

lemma starF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.starF f g = Audit.A5039s17.wustar f g := by
  unfold Audit.A5039.starF Audit.A5039s17.wustar
  rw [oneF_eq]
  by_cases hf : f = Audit.A5039s17.charOne
  · simp [hf]
  · by_cases hg : g = Audit.A5039s17.charOne
    · simp [hf, hg]
    · have hcond : (f ⊤ ⊓ g ⊤ = ⊤) ↔ (min (f Audit.A5039s17.oneI : ℝ) (g Audit.A5039s17.oneI : ℝ) = 1) := by
        have h1 : (⊤ : Audit.A5039.Pt) = Audit.A5039s17.oneI := rfl
        rw [h1]
        constructor
        · intro h; exact congrArg Subtype.val h
        · intro h; exact Subtype.ext h
      by_cases htop : f ⊤ ⊓ g ⊤ = ⊤
      · have htop' := hcond.mp htop
        simp [hf, hg, htop, htop', meetF_eq]
      · have htop' : ¬ (min (f Audit.A5039s17.oneI : ℝ) (g Audit.A5039s17.oneI : ℝ) = 1) := fun h => htop (hcond.mpr h)
        simp [hf, hg, htop, htop', wipe_meet_eq]

theorem solution : Audit.A5039.claim_17 ↔ Audit.A5039s17.claim_1 := by
  constructor
  · intro h f g hf hg
    obtain ⟨h1, h2, h3⟩ := h f g ((good_iff f).mpr hf) ((good_iff g).mpr hg)
    refine ⟨?_, ?_, ?_⟩
    · rw [← leftE_fn_eq, ← leftE_fn_eq, ← starF_eq, ← meetF_eq]; exact h1
    · intro hlt hf1 hg1 x
      have hlt' : f ⊤ ⊓ g ⊤ < ⊤ := hlt
      have hx := congrArg Subtype.val (h2 hlt' (oneF_eq.symm ▸ hf1) (oneF_eq.symm ▸ hg1) x)
      rw [rightE_eq, starF_eq] at hx
      by_cases hx1 : (x : ℝ) < 1
      · have hne : x ≠ ⊤ := fun e => ne_of_lt hx1 (congrArg Subtype.val e)
        simp only [hne, ite_false, rightE_eq, meetF_eq] at hx
        simp only [hx1, ite_true]; exact hx
      · have heq : x = ⊤ := Subtype.ext (le_antisymm x.2.2 (le_of_not_gt hx1))
        simp only [heq, ite_true] at hx
        simp only [hx1, ite_false]; rw [heq]; exact hx
    · intro heq hf1 hg1
      have heq' : f ⊤ ⊓ g ⊤ = ⊤ := Subtype.ext heq
      rw [← rightE_fn_eq, ← rightE_fn_eq, ← starF_eq, ← meetF_eq]
      exact h3 heq' (oneF_eq.symm ▸ hf1) (oneF_eq.symm ▸ hg1)
  · intro h f g hf hg
    obtain ⟨h1, h2, h3⟩ := h f g ((good_iff f).mp hf) ((good_iff g).mp hg)
    refine ⟨?_, ?_, ?_⟩
    · rw [leftE_fn_eq, leftE_fn_eq, starF_eq, meetF_eq]; exact h1
    · intro hlt hf1 hg1 x
      have hlt' : min (f Audit.A5039s17.oneI : ℝ) (g Audit.A5039s17.oneI : ℝ) < 1 := hlt
      have hx := h2 hlt' (oneF_eq ▸ hf1) (oneF_eq ▸ hg1) x
      apply Subtype.ext
      rw [rightE_eq, starF_eq]
      by_cases heq : x = ⊤
      · have hnotlt : ¬ ((x : ℝ) < 1) := by rw [heq]; exact not_lt_of_ge le_rfl
        simp only [heq, ite_true]; simp only [hnotlt, ite_false] at hx; rw [heq] at hx; exact hx
      · have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun e => heq (Subtype.ext e))
        simp only [heq, ite_false, rightE_eq, meetF_eq]; simp only [hxlt, ite_true] at hx; exact hx
    · intro heq hf1 hg1
      have heq' : min (f Audit.A5039s17.oneI : ℝ) (g Audit.A5039s17.oneI : ℝ) = 1 :=
        congrArg Subtype.val heq
      rw [rightE_fn_eq, rightE_fn_eq, starF_eq, meetF_eq]
      exact h3 heq' (oneF_eq ▸ hf1) (oneF_eq ▸ hg1)

end Sub.S5141
