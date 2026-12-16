import Mathlib
import Audit.A5039
import Audit.A5039s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5135

lemma supRange_eq (f : Audit.A5039.Fz) :
    (Audit.A5039.peak f : ℝ) = Audit.A5039s10.supRange f := by
  unfold Audit.A5039.peak Audit.A5039s10.supRange
  have hne : {r : ℝ | ∃ x : Audit.A5039s10.UnitI, r = (f x : ℝ)}.Nonempty := ⟨(f Audit.A5039s10.zeroI : ℝ), Audit.A5039s10.zeroI, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : Audit.A5039s10.UnitI, r = (f x : ℝ)} := ⟨1, by rintro r ⟨x, rfl⟩; exact (f x).2.2⟩
  have hmem : sSup {r : ℝ | ∃ x : Audit.A5039s10.UnitI, r = (f x : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s10.sSup_mem_unitI hne (by rintro r ⟨x, rfl⟩; exact (f x).2)
  apply le_antisymm
  · change (⨆ t, f t) ≤ ⟨sSup {r : ℝ | ∃ x : Audit.A5039s10.UnitI, r = (f x : ℝ)}, hmem⟩
    exact iSup_le fun t => le_csSup hbdd ⟨t, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨x, rfl⟩
    exact le_iSup f x

lemma normalized_iff (f : Audit.A5039.Fz) :
    Audit.A5039.normalized f ↔ Audit.A5039s10.IsNormal f := by
  unfold Audit.A5039.normalized Audit.A5039s10.IsNormal
  rw [← supRange_eq f]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma fConvex_iff (f : Audit.A5039.Fz) :
    Audit.A5039.fConvex f ↔ Audit.A5039s10.IsConvex f := Iff.rfl

lemma good_iff (f : Audit.A5039.Fz) :
    Audit.A5039.good f ↔ Audit.A5039s10.InL f :=
  and_congr (normalized_iff f) (fConvex_iff f)

lemma leftE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.leftE f x = Audit.A5039s10.fL f x := by
  apply Subtype.ext
  unfold Audit.A5039.leftE Audit.A5039s10.fL
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s10.UnitI, y ≤ x ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s10.UnitI, y ≤ x ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : y ≤ x, f y) ≤ Audit.A5039s10.fL f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f x)

lemma rightE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.rightE f x = Audit.A5039s10.fR f x := by
  apply Subtype.ext
  unfold Audit.A5039.rightE Audit.A5039s10.fR
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s10.UnitI, x ≤ y ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s10.UnitI, x ≤ y ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y, f y) ≤ Audit.A5039s10.fR f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f x)

lemma leftE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.leftE f = Audit.A5039s10.fL f :=
  funext (leftE_eq f)

lemma rightE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.rightE f = Audit.A5039s10.fR f :=
  funext (rightE_eq f)

lemma meetF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.meetF f g = Audit.A5039s10.fuzzyMeet f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.meetF Audit.A5039.conv Audit.A5039s10.fuzzyMeet
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s10.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s10.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊓ z = x, f y ⊓ g z) ≤ Audit.A5039s10.fuzzyMeet f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g x)

lemma joinF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.joinF f g = Audit.A5039s10.fuzzyJoin f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.joinF Audit.A5039.conv Audit.A5039s10.fuzzyJoin
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s10.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s10.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊔ z = x, f y ⊓ g z) ≤ Audit.A5039s10.fuzzyJoin f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.joinF f g x)

lemma front_eq (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    (Audit.A5039.front f : ℝ) = Audit.A5039s10.L1 f := by
  unfold Audit.A5039.front Audit.A5039s10.L1
  have htop : Audit.A5039.leftE f ⊤ = ⊤ := by
    apply le_antisymm le_top
    calc (⊤ : Audit.A5039.Pt) = Audit.A5039.peak f := hf.symm
      _ ≤ Audit.A5039.leftE f ⊤ :=
          iSup_le fun t => (le_iSup_of_le t (le_iSup_of_le (le_top : t ≤ ⊤) le_rfl) : f t ≤ Audit.A5039.leftE f ⊤)
  have htopPt : (⟨1, ⟨by norm_num, le_rfl⟩⟩ : Audit.A5039.Pt) = ⊤ := rfl
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fL f ⟨x, hx⟩ : ℝ)}.Nonempty := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [htopPt, ← leftE_eq f ⊤, htop]
    exact le_rfl
  have hbdd : BddBelow {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fL f ⟨x, hx⟩ : ℝ)} :=
    ⟨0, by rintro x ⟨hx, _⟩; exact hx.1⟩
  have hmem : sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fL f ⟨x, hx⟩ : ℝ)} ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf hne (by rintro x ⟨hx, _⟩; exact hx.1), ?_⟩
    exact le_trans (csInf_le hbdd ⟨⟨by norm_num, le_rfl⟩, by
      rw [htopPt, ← leftE_eq f ⊤, htop]; exact le_rfl⟩) le_rfl
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro x ⟨hx, h1⟩
    have hmem' : (⟨x, hx⟩ : Audit.A5039.Pt) ∈ {t | Audit.A5039.leftE f t = ⊤} := by
      apply Subtype.ext
      rw [leftE_eq f ⟨x, hx⟩]
      exact le_antisymm (Audit.A5039s10.fL f ⟨x, hx⟩).2.2 h1
    exact sInf_le hmem'
  · change ⟨sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fL f ⟨x, hx⟩ : ℝ)}, hmem⟩ ≤
      sInf {x : Audit.A5039.Pt | Audit.A5039.leftE f x = ⊤}
    refine le_sInf ?_
    intro t ht
    refine csInf_le hbdd ⟨t.2, ?_⟩
    rw [← leftE_eq f t, ht]
    exact le_rfl

lemma back_eq (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    (Audit.A5039.back f : ℝ) = Audit.A5039s10.R1 f := by
  unfold Audit.A5039.back Audit.A5039s10.R1
  have hbot : Audit.A5039.rightE f ⊥ = ⊤ := by
    apply le_antisymm le_top
    rw [← hf]
    exact iSup_le fun t => (le_iSup_of_le t (le_iSup_of_le (bot_le : ⊥ ≤ t) le_rfl) : f t ≤ Audit.A5039.rightE f ⊥)
  have hbotPt : (⟨0, ⟨le_rfl, by norm_num⟩⟩ : Audit.A5039.Pt) = ⊥ := rfl
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fR f ⟨x, hx⟩ : ℝ)}.Nonempty := by
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [hbotPt, ← rightE_eq f ⊥, hbot]
    exact le_rfl
  have hbdd : BddAbove {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fR f ⟨x, hx⟩ : ℝ)} :=
    ⟨1, by rintro x ⟨hx, _⟩; exact hx.2⟩
  have hmem : sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fR f ⟨x, hx⟩ : ℝ)} ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_trans (le_rfl : (0 : ℝ) ≤ 0) (le_csSup hbdd ⟨⟨le_rfl, by norm_num⟩, by
      rw [hbotPt, ← rightE_eq f ⊥, hbot]; exact le_rfl⟩), ?_⟩
    exact csSup_le hne (by rintro x ⟨hx, _⟩; exact hx.2)
  apply le_antisymm
  · change sSup {x : Audit.A5039.Pt | Audit.A5039.rightE f x = ⊤} ≤
      ⟨sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s10.fR f ⟨x, hx⟩ : ℝ)}, hmem⟩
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
      exact le_antisymm (Audit.A5039s10.fR f ⟨x, hx⟩).2.2 h1
    exact le_sSup hmem'

lemma front_le_back (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    Audit.A5039.front f ≤ Audit.A5039.back f := by
  by_contra hlt
  have hlt' : Audit.A5039.back f < Audit.A5039.front f := lt_of_not_ge hlt
  obtain ⟨t, ht1, ht2⟩ := exists_between hlt'
  have hL : Audit.A5039.leftE f t < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro htop
    have : Audit.A5039.front f ≤ t := sInf_le htop
    exact not_lt_of_ge this ht2
  have hR : Audit.A5039.rightE f t < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro htop
    have : t ≤ Audit.A5039.back f := le_sSup htop
    exact not_lt_of_ge this ht1
  have hmax : Audit.A5039.leftE f t ⊔ Audit.A5039.rightE f t < ⊤ := max_lt hL hR
  have hpeak : Audit.A5039.peak f ≤ Audit.A5039.leftE f t ⊔ Audit.A5039.rightE f t := by
    refine iSup_le fun y => ?_
    rcases le_total y t with hy | hy
    · exact le_trans (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f t) le_sup_left
    · exact le_trans (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f t) le_sup_right
  rw [hf] at hpeak
  exact not_lt_of_ge hpeak hmax

theorem solution : Audit.A5039.claim_10 ↔ Audit.A5039s10.claim_1 := by
  constructor
  · intro h f hf
    dsimp only
    intro x
    have hfg := (good_iff f).mpr hf
    have hx := h f hfg x
    have h1 := front_eq f hfg.1
    have h2 := back_eq f hfg.1
    have hfb := front_le_back f hfg.1
    refine ⟨fun hlt => ?_, fun hlt1 hlt2 => ?_, fun hgt => ?_⟩
    · have hlt' : x < Audit.A5039.front f := by
        change (x : ℝ) < (Audit.A5039.front f : ℝ); rw [h1]; exact hlt
      unfold Audit.A5039.piece at hx
      simp only [hlt', ite_true, leftE_eq] at hx
      exact congrArg Subtype.val hx
    · have hlt1' : Audit.A5039.front f < x := by
        change (Audit.A5039.front f : ℝ) < (x : ℝ); rw [h1]; exact hlt1
      have hlt2' : x < Audit.A5039.back f := by
        change (x : ℝ) < (Audit.A5039.back f : ℝ); rw [h2]; exact hlt2
      unfold Audit.A5039.piece at hx
      simp only [not_lt_of_gt hlt1', ne_of_gt hlt1', hlt2', ite_false, ite_true] at hx
      exact congrArg Subtype.val hx
    · have hgt' : Audit.A5039.back f < x := by
        change (Audit.A5039.back f : ℝ) < (x : ℝ); rw [h2]; exact hgt
      have hgt1' : Audit.A5039.front f < x := lt_of_le_of_lt hfb hgt'
      unfold Audit.A5039.piece at hx
      simp only [not_lt_of_gt hgt1', ne_of_gt hgt1',
          not_lt_of_gt hgt', ne_of_gt hgt', ite_false, rightE_eq] at hx
      exact congrArg Subtype.val hx
  · intro h f hf x
    have h1 := front_eq f hf.1
    have h2 := back_eq f hf.1
    obtain ⟨ha, hb, hc⟩ := h f ((good_iff f).mp hf) x
    unfold Audit.A5039.piece
    by_cases c1 : x < Audit.A5039.front f
    · simp only [c1, ite_true, leftE_eq]
      exact Subtype.ext (ha (by rw [← h1]; exact c1))
    · simp only [c1, ite_false]
      by_cases c2 : x = Audit.A5039.front f
      · simp only [c2, ite_true]
      · simp only [c2, ite_false]
        have hgt1 : Audit.A5039.front f < x := lt_of_le_of_ne (le_of_not_gt c1) (Ne.symm c2)
        by_cases c3 : x < Audit.A5039.back f
        · simp only [c3, ite_true]
          exact Subtype.ext (hb (by rw [← h1]; exact hgt1) (by rw [← h2]; exact c3))
        · simp only [c3, ite_false]
          by_cases c4 : x = Audit.A5039.back f
          · simp only [c4, ite_true]
          · simp only [c4, ite_false, rightE_eq]
            have hgt2 : Audit.A5039.back f < x := lt_of_le_of_ne (le_of_not_gt c3) (Ne.symm c4)
            exact Subtype.ext (hc (by rw [← h2]; exact hgt2))

end Sub.S5135
