import Mathlib
import Audit.A5039
import Audit.A5039s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5146

lemma supRange_eq (f : Audit.A5039.Fz) :
    (Audit.A5039.peak f : ℝ) = Audit.A5039s19.supRange f := by
  unfold Audit.A5039.peak Audit.A5039s19.supRange
  have hne : {r : ℝ | ∃ x : Audit.A5039s19.UnitI, r = (f x : ℝ)}.Nonempty := ⟨(f Audit.A5039s19.zeroI : ℝ), Audit.A5039s19.zeroI, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : Audit.A5039s19.UnitI, r = (f x : ℝ)} := ⟨1, by rintro r ⟨x, rfl⟩; exact (f x).2.2⟩
  have hmem : sSup {r : ℝ | ∃ x : Audit.A5039s19.UnitI, r = (f x : ℝ)} ∈ Set.Icc (0 : ℝ) 1 :=
    Audit.A5039s19.sSup_mem_unitI hne (by rintro r ⟨x, rfl⟩; exact (f x).2)
  apply le_antisymm
  · change (⨆ t, f t) ≤ ⟨sSup {r : ℝ | ∃ x : Audit.A5039s19.UnitI, r = (f x : ℝ)}, hmem⟩
    exact iSup_le fun t => le_csSup hbdd ⟨t, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨x, rfl⟩
    exact le_iSup f x

lemma normalized_iff (f : Audit.A5039.Fz) :
    Audit.A5039.normalized f ↔ Audit.A5039s19.IsNormal f := by
  unfold Audit.A5039.normalized Audit.A5039s19.IsNormal
  rw [← supRange_eq f]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma fConvex_iff (f : Audit.A5039.Fz) :
    Audit.A5039.fConvex f ↔ Audit.A5039s19.IsConvex f := Iff.rfl

lemma good_iff (f : Audit.A5039.Fz) :
    Audit.A5039.good f ↔ Audit.A5039s19.InL f :=
  and_congr (normalized_iff f) (fConvex_iff f)

lemma leftE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.leftE f x = Audit.A5039s19.fL f x := by
  apply Subtype.ext
  unfold Audit.A5039.leftE Audit.A5039s19.fL
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s19.UnitI, y ≤ x ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s19.UnitI, y ≤ x ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : y ≤ x, f y) ≤ Audit.A5039s19.fL f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.leftE f x)

lemma rightE_eq (f : Audit.A5039.Fz) (x : Audit.A5039.Pt) :
    Audit.A5039.rightE f x = Audit.A5039s19.fR f x := by
  apply Subtype.ext
  unfold Audit.A5039.rightE Audit.A5039s19.fR
  dsimp only
  have hne : {r : ℝ | ∃ y : Audit.A5039s19.UnitI, x ≤ y ∧ r = (f y : ℝ)}.Nonempty :=
    ⟨(f x : ℝ), x, le_rfl, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y : Audit.A5039s19.UnitI, x ≤ y ∧ r = (f y : ℝ)} :=
    ⟨1, by rintro r ⟨y, _, rfl⟩; exact (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ _ : x ≤ y, f y) ≤ Audit.A5039s19.fR f x
    exact iSup_le fun y => iSup_le fun hy => le_csSup hbdd ⟨y, hy, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, hy, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le hy le_rfl) : f y ≤ Audit.A5039.rightE f x)

lemma leftE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.leftE f = Audit.A5039s19.fL f :=
  funext (leftE_eq f)

lemma rightE_fn_eq (f : Audit.A5039.Fz) : Audit.A5039.rightE f = Audit.A5039s19.fR f :=
  funext (rightE_eq f)

lemma meetF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.meetF f g = Audit.A5039s19.fuzzyMeet f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.meetF Audit.A5039.conv Audit.A5039s19.fuzzyMeet
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s19.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, min_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s19.UnitI, min y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊓ z = x, f y ⊓ g z) ≤ Audit.A5039s19.fuzzyMeet f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g x)

lemma joinF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.joinF f g = Audit.A5039s19.fuzzyJoin f g := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.joinF Audit.A5039.conv Audit.A5039s19.fuzzyJoin
  dsimp only
  have hne : {r : ℝ | ∃ y z : Audit.A5039s19.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)}.Nonempty :=
    ⟨min (f x : ℝ) (g x : ℝ), x, x, max_self x, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ y z : Audit.A5039s19.UnitI, max y z = x ∧ r = min (f y : ℝ) (g z : ℝ)} :=
    ⟨1, by rintro r ⟨y, z, _, rfl⟩; exact le_trans (min_le_left _ _) (f y).2.2⟩
  apply le_antisymm
  · change (⨆ y, ⨆ z, ⨆ _ : y ⊔ z = x, f y ⊓ g z) ≤ Audit.A5039s19.fuzzyJoin f g x
    exact iSup_le fun y => iSup_le fun z => iSup_le fun h => le_csSup hbdd ⟨y, z, h, rfl⟩
  · refine csSup_le hne ?_
    rintro r ⟨y, z, h, rfl⟩
    exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le h le_rfl)) : f y ⊓ g z ≤ Audit.A5039.joinF f g x)

lemma front_eq (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    (Audit.A5039.front f : ℝ) = Audit.A5039s19.L1 f := by
  unfold Audit.A5039.front Audit.A5039s19.L1
  have htop : Audit.A5039.leftE f ⊤ = ⊤ := by
    apply le_antisymm le_top
    calc (⊤ : Audit.A5039.Pt) = Audit.A5039.peak f := hf.symm
      _ ≤ Audit.A5039.leftE f ⊤ :=
          iSup_le fun t => (le_iSup_of_le t (le_iSup_of_le (le_top : t ≤ ⊤) le_rfl) : f t ≤ Audit.A5039.leftE f ⊤)
  have htopPt : (⟨1, ⟨by norm_num, le_rfl⟩⟩ : Audit.A5039.Pt) = ⊤ := rfl
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fL f ⟨x, hx⟩ : ℝ)}.Nonempty := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [htopPt, ← leftE_eq f ⊤, htop]
    exact le_rfl
  have hbdd : BddBelow {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fL f ⟨x, hx⟩ : ℝ)} :=
    ⟨0, by rintro x ⟨hx, _⟩; exact hx.1⟩
  have hmem : sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fL f ⟨x, hx⟩ : ℝ)} ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_csInf hne (by rintro x ⟨hx, _⟩; exact hx.1), ?_⟩
    exact le_trans (csInf_le hbdd ⟨⟨by norm_num, le_rfl⟩, by
      rw [htopPt, ← leftE_eq f ⊤, htop]; exact le_rfl⟩) le_rfl
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro x ⟨hx, h1⟩
    have hmem' : (⟨x, hx⟩ : Audit.A5039.Pt) ∈ {t | Audit.A5039.leftE f t = ⊤} := by
      apply Subtype.ext
      rw [leftE_eq f ⟨x, hx⟩]
      exact le_antisymm (Audit.A5039s19.fL f ⟨x, hx⟩).2.2 h1
    exact sInf_le hmem'
  · change ⟨sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fL f ⟨x, hx⟩ : ℝ)}, hmem⟩ ≤
      sInf {x : Audit.A5039.Pt | Audit.A5039.leftE f x = ⊤}
    refine le_sInf ?_
    intro t ht
    refine csInf_le hbdd ⟨t.2, ?_⟩
    rw [← leftE_eq f t, ht]
    exact le_rfl

lemma back_eq (f : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) :
    (Audit.A5039.back f : ℝ) = Audit.A5039s19.R1 f := by
  unfold Audit.A5039.back Audit.A5039s19.R1
  have hbot : Audit.A5039.rightE f ⊥ = ⊤ := by
    apply le_antisymm le_top
    rw [← hf]
    exact iSup_le fun t => (le_iSup_of_le t (le_iSup_of_le (bot_le : ⊥ ≤ t) le_rfl) : f t ≤ Audit.A5039.rightE f ⊥)
  have hbotPt : (⟨0, ⟨le_rfl, by norm_num⟩⟩ : Audit.A5039.Pt) = ⊥ := rfl
  have hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fR f ⟨x, hx⟩ : ℝ)}.Nonempty := by
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [hbotPt, ← rightE_eq f ⊥, hbot]
    exact le_rfl
  have hbdd : BddAbove {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fR f ⟨x, hx⟩ : ℝ)} :=
    ⟨1, by rintro x ⟨hx, _⟩; exact hx.2⟩
  have hmem : sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fR f ⟨x, hx⟩ : ℝ)} ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨le_trans (le_rfl : (0 : ℝ) ≤ 0) (le_csSup hbdd ⟨⟨le_rfl, by norm_num⟩, by
      rw [hbotPt, ← rightE_eq f ⊥, hbot]; exact le_rfl⟩), ?_⟩
    exact csSup_le hne (by rintro x ⟨hx, _⟩; exact hx.2)
  apply le_antisymm
  · change sSup {x : Audit.A5039.Pt | Audit.A5039.rightE f x = ⊤} ≤
      ⟨sSup {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (Audit.A5039s19.fR f ⟨x, hx⟩ : ℝ)}, hmem⟩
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
      exact le_antisymm (Audit.A5039s19.fR f ⟨x, hx⟩).2.2 h1
    exact le_sSup hmem'

lemma oneF_eq : Audit.A5039.oneF = Audit.A5039s19.charOne := by
  funext x
  apply Subtype.ext
  unfold Audit.A5039.oneF Audit.A5039.atom Audit.A5039.band Audit.A5039s19.charOne
  by_cases hx : (x : ℝ) = 1
  · have hx' : x = ⊤ := Subtype.ext hx
    simp [hx', Audit.A5039s19.oneI]
  · have hx' : x ≠ ⊤ := fun h => hx (congrArg Subtype.val h)
    simp [hx, hx', Audit.A5039s19.zeroI]

lemma wipe_meet_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.wipe (Audit.A5039.meetF f g) = Audit.A5039s19.barwedge f g := by
  funext x
  unfold Audit.A5039.wipe Audit.A5039s19.barwedge
  rw [meetF_eq f g]
  by_cases hx : (x : ℝ) < 1
  · have hx' : x ≠ ⊤ := fun h => ne_of_lt hx (congrArg Subtype.val h)
    simp [hx, hx']
  · have hx' : x = ⊤ := Subtype.ext (le_antisymm x.2.2 (le_of_not_gt hx))
    simp [hx', Audit.A5039s19.zeroI]
    rfl

lemma starF_eq (f g : Audit.A5039.Fz) :
    Audit.A5039.starF f g = Audit.A5039s19.wustar f g := by
  unfold Audit.A5039.starF Audit.A5039s19.wustar
  rw [oneF_eq]
  by_cases hf : f = Audit.A5039s19.charOne
  · simp [hf]
  · by_cases hg : g = Audit.A5039s19.charOne
    · simp [hf, hg]
    · have hcond : (f ⊤ ⊓ g ⊤ = ⊤) ↔ (min (f Audit.A5039s19.oneI : ℝ) (g Audit.A5039s19.oneI : ℝ) = 1) := by
        have h1 : (⊤ : Audit.A5039.Pt) = Audit.A5039s19.oneI := rfl
        rw [h1]
        constructor
        · intro h; exact congrArg Subtype.val h
        · intro h; exact Subtype.ext h
      by_cases htop : f ⊤ ⊓ g ⊤ = ⊤
      · have htop' := hcond.mp htop
        simp [hf, hg, htop, htop', meetF_eq]
      · have htop' : ¬ (min (f Audit.A5039s19.oneI : ℝ) (g Audit.A5039s19.oneI : ℝ) = 1) := fun h => htop (hcond.mpr h)
        simp [hf, hg, htop, htop', wipe_meet_eq]

lemma star_norm (f g : Audit.A5039.Fz) (hf : Audit.A5039.normalized f) (hg : Audit.A5039.normalized g) :
    Audit.A5039.normalized (Audit.A5039.starF f g) := by
  have hmeet_norm : Audit.A5039.normalized (Audit.A5039.meetF f g) := by
    apply Subtype.ext
    apply le_antisymm (Audit.A5039.peak (Audit.A5039.meetF f g)).2.2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hf1 : (1 : ℝ) - ε < Audit.A5039.peak f := by rw [hf]; change (1 : ℝ) - ε < 1; linarith
    have hg1 : (1 : ℝ) - ε < Audit.A5039.peak g := by rw [hg]; change (1 : ℝ) - ε < 1; linarith
    have hfx : ∃ y : Audit.A5039.Pt, (1 : ℝ) - ε < (f y : ℝ) := by
      by_contra hall; push_neg at hall
      have hle : (Audit.A5039.peak f : ℝ) ≤ 1 - ε := by
        rw [supRange_eq]
        exact csSup_le ⟨(f Audit.A5039s19.zeroI : ℝ), Audit.A5039s19.zeroI, rfl⟩
          (by rintro r ⟨y, rfl⟩; exact hall y)
      linarith
    have hgx : ∃ z : Audit.A5039.Pt, (1 : ℝ) - ε < (g z : ℝ) := by
      by_contra hall; push_neg at hall
      have hle : (Audit.A5039.peak g : ℝ) ≤ 1 - ε := by
        rw [supRange_eq]
        exact csSup_le ⟨(g Audit.A5039s19.zeroI : ℝ), Audit.A5039s19.zeroI, rfl⟩
          (by rintro r ⟨z, rfl⟩; exact hall z)
      linarith
    rcases hfx with ⟨y, hy⟩
    rcases hgx with ⟨z, hz⟩
    have hm : min (f y : ℝ) (g z : ℝ) ≤ (Audit.A5039.meetF f g (y ⊓ z) : ℝ) :=
      (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le rfl le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g (y ⊓ z))
    have hp : (Audit.A5039.meetF f g (y ⊓ z) : ℝ) ≤ (Audit.A5039.peak (Audit.A5039.meetF f g) : ℝ) :=
      le_iSup (Audit.A5039.meetF f g) (y ⊓ z)
    have hmin : (1 : ℝ) - ε < min (f y : ℝ) (g z : ℝ) := lt_min hy hz
    change (1 : ℝ) ≤ (Audit.A5039.peak (Audit.A5039.meetF f g) : ℝ) + ε
    linarith
  unfold Audit.A5039.starF
  by_cases h1 : f = Audit.A5039.oneF
  · simp [h1, hg]
  · by_cases h2 : g = Audit.A5039.oneF
    · simp [h1, h2, hf]
    · by_cases h3 : f ⊤ ⊓ g ⊤ = ⊤
      · simp [h1, h2, h3, hmeet_norm]
      · simp only [h1, h2, h3, ite_false]
        apply Subtype.ext
        apply le_antisymm (Audit.A5039.peak (Audit.A5039.wipe (Audit.A5039.meetF f g))).2.2
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlt : min (f ⊤ : ℝ) (g ⊤ : ℝ) < 1 :=
          lt_of_le_of_ne (le_trans (min_le_left _ _) (f ⊤).2.2) (fun e => h3 (Subtype.ext e))
        set δ := min ε (1 - min (f ⊤ : ℝ) (g ⊤ : ℝ)) with hδ_def
        have hδpos : 0 < δ := lt_min hε (by linarith)
        have hfx : ∃ y : Audit.A5039.Pt, (1 : ℝ) - δ / 2 < (f y : ℝ) := by
          by_contra hall; push_neg at hall
          have hle : (Audit.A5039.peak f : ℝ) ≤ 1 - δ / 2 := by
            rw [supRange_eq]
            exact csSup_le ⟨(f Audit.A5039s19.zeroI : ℝ), Audit.A5039s19.zeroI, rfl⟩
              (by rintro r ⟨y, rfl⟩; exact hall y)
          have : (Audit.A5039.peak f : ℝ) = 1 := congrArg Subtype.val hf
          linarith
        have hgx : ∃ z : Audit.A5039.Pt, (1 : ℝ) - δ / 2 < (g z : ℝ) := by
          by_contra hall; push_neg at hall
          have hle : (Audit.A5039.peak g : ℝ) ≤ 1 - δ / 2 := by
            rw [supRange_eq]
            exact csSup_le ⟨(g Audit.A5039s19.zeroI : ℝ), Audit.A5039s19.zeroI, rfl⟩
              (by rintro r ⟨z, rfl⟩; exact hall z)
          have : (Audit.A5039.peak g : ℝ) = 1 := congrArg Subtype.val hg
          linarith
        rcases hfx with ⟨y, hy⟩
        rcases hgx with ⟨z, hz⟩
        have hne : y ⊓ z ≠ ⊤ := by
          intro htop
          have hytop : y = ⊤ := le_antisymm le_top (htop.ge.trans inf_le_left)
          have hztop : z = ⊤ := le_antisymm le_top (htop.ge.trans inf_le_right)
          subst hytop; subst hztop
          have hmin : (1 : ℝ) - δ / 2 < min (f ⊤ : ℝ) (g ⊤ : ℝ) := lt_min hy hz
          have hδle : δ ≤ 1 - min (f ⊤ : ℝ) (g ⊤ : ℝ) := min_le_right _ _
          linarith
        have hm : min (f y : ℝ) (g z : ℝ) ≤ (Audit.A5039.wipe (Audit.A5039.meetF f g) (y ⊓ z) : ℝ) := by
          unfold Audit.A5039.wipe
          simp only [hne, ite_false]
          exact (le_iSup_of_le y (le_iSup_of_le z (le_iSup_of_le rfl le_rfl)) : f y ⊓ g z ≤ Audit.A5039.meetF f g (y ⊓ z))
        have hp : (Audit.A5039.wipe (Audit.A5039.meetF f g) (y ⊓ z) : ℝ) ≤
            (Audit.A5039.peak (Audit.A5039.wipe (Audit.A5039.meetF f g)) : ℝ) :=
          le_iSup (Audit.A5039.wipe (Audit.A5039.meetF f g)) (y ⊓ z)
        have hmin : (1 : ℝ) - δ / 2 < min (f y : ℝ) (g z : ℝ) := lt_min hy hz
        have hδle : δ ≤ ε := min_le_left _ _
        change (1 : ℝ) ≤ (Audit.A5039.peak (Audit.A5039.wipe (Audit.A5039.meetF f g)) : ℝ) + ε
        linarith

theorem solution : Audit.A5039.claim_19 ↔ Audit.A5039s19.claim_1 := by
  constructor
  · intro h f g hf hg
    have hfg := (good_iff f).mpr hf
    have hgg := (good_iff g).mpr hg
    have res := congrArg Subtype.val (h f g hfg hgg)
    rw [back_eq _ (star_norm f g hfg.1 hgg.1), starF_eq] at res
    change Audit.A5039s19.R1 (Audit.A5039s19.wustar f g) =
      min (Audit.A5039.back f : ℝ) (Audit.A5039.back g : ℝ) at res
    rw [back_eq f hfg.1, back_eq g hgg.1] at res
    exact res
  · intro h f g hf hg
    apply Subtype.ext
    have res := h f g ((good_iff f).mp hf) ((good_iff g).mp hg)
    rw [← back_eq f hf.1, ← back_eq g hg.1, ← starF_eq, ← back_eq _ (star_norm f g hf.1 hg.1)] at res
    exact res

end Sub.S5146
