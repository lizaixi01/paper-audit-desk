import Mathlib
import Audit.A5039
import Audit.A5039s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5136

lemma supRange_eq (f : Audit.A5039.Fz) :
    (Audit.A5039.peak f : ℝ) = Audit.A5039s11.supRange f := by
  unfold Audit.A5039.peak Audit.A5039s11.supRange
  have hne : {r : ℝ | ∃ x : Audit.A5039s11.UnitI, r = (f x : ℝ)}.Nonempty := ⟨(f Audit.A5039s11.zeroI : ℝ), Audit.A5039s11.zeroI, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : Audit.A5039s11.UnitI, r = (f x : ℝ)} := ⟨1, by rintro r ⟨x, rfl⟩; exact (f x).2.2⟩
  have hmem : sSup {r : ℝ | ∃ x : Audit.A5039s11.UnitI, r = (f x : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s11.sSup_mem_unitI hne (by rintro r ⟨x, rfl⟩; exact (f x).2)
  apply le_antisymm
  · change (⨆ t, f t) ≤ ⟨sSup {r : ℝ | ∃ x : Audit.A5039s11.UnitI, r = (f x : ℝ)}, hmem⟩
    exact iSup_le fun t => le_csSup hbdd ⟨t, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨x, rfl⟩
    exact le_iSup f x

lemma normalized_iff (f : Audit.A5039.Fz) :
    Audit.A5039.normalized f ↔ Audit.A5039s11.IsNormal f := by
  unfold Audit.A5039.normalized Audit.A5039s11.IsNormal
  rw [← supRange_eq f]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma fConvex_iff (f : Audit.A5039.Fz) :
    Audit.A5039.fConvex f ↔ Audit.A5039s11.IsConvex f := Iff.rfl

lemma good_iff (f : Audit.A5039.Fz) :
    Audit.A5039.good f ↔ Audit.A5039s11.InL f :=
  and_congr (normalized_iff f) (fConvex_iff f)

lemma leftE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.leftE f x = Audit.A5039s11.fL f x := by
  apply Subtype.ext
  unfold Audit.A5039.leftE Audit.A5039s11.fL
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s11.UnitI, y ≤ x ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s11.UnitI, y ≤ x ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : y ≤ x, f y) ≤ Audit.A5039s11.fL f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f x)

lemma rightE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.rightE f x = Audit.A5039s11.fR f x := by
  apply Subtype.ext
  unfold Audit.A5039.rightE Audit.A5039s11.fR
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s11.UnitI, x ≤ y ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s11.UnitI, x ≤ y ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y, f y) ≤ Audit.A5039s11.fR f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f x)

lemma leftE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.leftE f = Audit.A5039s11.fL f :=
  funext (leftE_eq f)

lemma rightE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.rightE f = Audit.A5039s11.fR f :=
  funext (rightE_eq f)

lemma meetF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.meetF f g = Audit.A5039s11.fuzzyMeet f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.meetF Audit.A5039.conv Audit.A5039s11.fuzzyMeet
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s11.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s11.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊓ z = x, f y ⊓ g z) ≤ Audit.A5039s11.fuzzyMeet f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g x)

lemma joinF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.joinF f g = Audit.A5039s11.fuzzyJoin f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.joinF Audit.A5039.conv Audit.A5039s11.fuzzyJoin
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s11.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s11.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊔ z = x, f y ⊓ g z) ≤ Audit.A5039s11.fuzzyJoin f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.joinF f g x)

lemma front_eq (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    (Audit.A5039.front f : ℝ) = Audit.A5039s11.L1 f := by
  unfold Audit.A5039.front Audit.A5039s11.L1
  have htop : Audit.A5039.leftE f ⊤ = ⊤ := by
    apply le_antisymm le_top
    calc (⊤ : Audit.A5039.Pt) = Audit.A5039.peak f := hf.symm
      _ ≤ Audit.A5039.leftE f ⊤ :=
          iSup_le fun t => (le_iSup_of_le t (le_iSup_of_le (le_top : t ≤ ⊤) le_rfl) : f t ≤ Audit.A5039.leftE f ⊤)
  have htopPt : (⟨1, ⟨by norm_num, le_rfl⟩⟩ : Audit.A5039.Pt) = ⊤ := rfl
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fL f ⟨x, hx⟩ : ℝ)}.Nonempty := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [htopPt, ← leftE_eq f ⊤, htop]
    exact le_rfl
  have hbdd : BddBelow {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fL f ⟨x, hx⟩ : ℝ)} :=
    ⟨0, by rintro x ⟨hx, _⟩; exact hx.1⟩
  have hmem : sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fL f ⟨x, hx⟩ : ℝ)} ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf hne (by rintro x ⟨hx, _⟩; exact hx.1), ?_⟩
    exact le_trans (csInf_le hbdd ⟨⟨by norm_num, le_rfl⟩, by
      rw [htopPt, ← leftE_eq f ⊤, htop]; exact le_rfl⟩) le_rfl
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro x ⟨hx, h1⟩
    have hmem' : (⟨x, hx⟩ : Audit.A5039.Pt) ∈ {t | Audit.A5039.leftE f t = ⊤} := by
      apply Subtype.ext
      rw [leftE_eq f ⟨x, hx⟩]
      exact le_antisymm (Audit.A5039s11.fL f ⟨x, hx⟩).2.2 h1
    exact sInf_le hmem'
  · change ⟨sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fL f ⟨x, hx⟩ : ℝ)}, hmem⟩ ≤
      sInf {x : Audit.A5039.Pt | Audit.A5039.leftE f x = ⊤}
    refine le_sInf ?_
    intro t ht
    refine csInf_le hbdd ⟨t.2, ?_⟩
    rw [← leftE_eq f t, ht]
    exact le_rfl

lemma back_eq (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    (Audit.A5039.back f : ℝ) = Audit.A5039s11.R1 f := by
  unfold Audit.A5039.back Audit.A5039s11.R1
  have hbot : Audit.A5039.rightE f ⊥ = ⊤ := by
    apply le_antisymm le_top
    rw [← hf]
    exact iSup_le fun t => (le_iSup_of_le t (le_iSup_of_le (bot_le : ⊥ ≤ t) le_rfl) : f t ≤ Audit.A5039.rightE f ⊥)
  have hbotPt : (⟨0, ⟨le_rfl, by norm_num⟩⟩ : Audit.A5039.Pt) = ⊥ := rfl
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fR f ⟨x, hx⟩ : ℝ)}.Nonempty := by
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [hbotPt, ← rightE_eq f ⊥, hbot]
    exact le_rfl
  have hbdd : BddAbove {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fR f ⟨x, hx⟩ : ℝ)} :=
    ⟨1, by rintro x ⟨hx, _⟩; exact hx.2⟩
  have hmem : sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fR f ⟨x, hx⟩ : ℝ)} ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_trans (le_rfl : (0 : ℝ) ≤ 0) (le_csSup hbdd ⟨⟨le_rfl, by norm_num⟩, by
      rw [hbotPt, ← rightE_eq f ⊥, hbot]; exact le_rfl⟩), ?_⟩
    exact csSup_le hne (by rintro x ⟨hx, _⟩; exact hx.2)
  apply le_antisymm
  · change sSup {x : Audit.A5039.Pt | Audit.A5039.rightE f x = ⊤} ≤
      ⟨sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s11.fR f ⟨x, hx⟩ : ℝ)}, hmem⟩
    refine sSup_le ?_
    intro t ht
    refine le_csSup hbdd ⟨t.2, ?_⟩
    rw [← rightE_eq f t, ht]
    exact le_rfl
  · refine csSup_le hne ?_
    rintro x ⟨hx, h1⟩
    have hmem' : (⟨x, hx⟩ : Audit.A5039.Pt) ∈ {t | Audit.A5039.rightE f t = ⊤} := by
      apply Subtype.ext
      rw [rightE_eq f ⟨x, hx⟩]
      exact le_antisymm (Audit.A5039s11.fR f ⟨x, hx⟩).2.2 h1
    exact le_sSup hmem'

lemma tail_eq_sSup (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) (hx : (x : ℝ) < 1) :
    (Audit.A5039.tail f x : ℝ) =
      sSup {r : ℝ | ∃ y : Audit.A5039s11.UnitI, x ≤ y ∧ (y : ℝ) < 1 ∧ r = (f y : ℝ)} := by
  unfold Audit.A5039.tail
  have hne : {r : ℝ | ∃ y : Audit.A5039s11.UnitI, x ≤ y ∧ (y : ℝ) < 1 ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, hx, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s11.UnitI, x ≤ y ∧ (y : ℝ) < 1 ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, _, rfl⟩; exact (f y).2.2⟩
  have hmem : sSup {r : ℝ | ∃ y : Audit.A5039s11.UnitI, x ≤ y ∧ (y : ℝ) < 1 ∧ r = (f y : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s11.sSup_mem_unitI hne (by rintro r ⟨y, _, _, rfl⟩; exact (f y).2)
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y ∧ y < ⊤, f y) ≤ ⟨_, hmem⟩
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy.1, hy.2, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy1, hy2, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le ⟨hy1, hy2⟩ le_rfl) : f y ≤ Audit.A5039.tail f x)

theorem solution : Audit.A5039.claim_11 ↔ Audit.A5039s11.claim_1 := by
  constructor
  · intro h f hf hR x hx
    have hfg := (good_iff f).mpr hf
    have hR' : Audit.A5039.back f < ⊤ := by
      change (Audit.A5039.back f : ℝ) < 1
      rw [back_eq f hfg.1]; exact hR
    have hx' : x < ⊤ := hx
    have heq := congrArg Subtype.val (h f hfg hR' x hx')
    rw [rightE_eq, tail_eq_sSup f x hx] at heq
    exact heq
  · intro h f hf hR x hx
    apply Subtype.ext
    have hR' : Audit.A5039s11.R1 f < 1 := by
      rw [← back_eq f hf.1]; exact hR
    rw [rightE_eq, tail_eq_sSup f x hx]
    exact h f ((good_iff f).mp hf) hR' x hx

end Sub.S5136
