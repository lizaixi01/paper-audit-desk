import Audit.A4765
import Audit.A4765s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6807

open scoped Classical

private lemma sup_mem_Icc {X : Type} [CompleteLattice X] {a b : X}
    {V : Set X} (hV : V ⊆ Set.Icc a b) (hne : V.Nonempty) : sSup V ∈ Set.Icc a b := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨(hV hv).1.trans (le_sSup hv), sSup_le fun w hw => (hV hw).2⟩

private lemma onLeftSub_iff_icc {X : Type} [CompleteLattice X] {a b : X}
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onLeftSub (Set.Icc a b) R ↔
      (Audit.A4765s28.IsTSubnormIcc T ∧ Audit.A4765s28.IsLeftContinuousIcc T) := by
  constructor
  · rintro ⟨⟨_, hmono, hcomm, hassoc, hinf⟩, hlc⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y z hyz
      rw [heq, heq]
      exact hmono x.1 x.2 y.1 y.2 z.1 z.2 hyz
    · intro x y
      apply Subtype.ext
      rw [heq, heq]
      exact hcomm x.1 x.2 y.1 y.2
    · intro x y z
      apply Subtype.ext
      rw [heq, heq, heq, heq]
      exact hassoc x.1 x.2 y.1 y.2 z.1 z.2
    · intro x y
      rw [heq]
      exact hinf x.1 x.2 y.1 y.2
    · intro x S hSne hs
      rw [heq]
      have hsub : Subtype.val '' S ⊆ Set.Icc a b := by
        rintro _ ⟨s, _, rfl⟩
        exact s.2
      rw [hlc x.1 x.2 (Subtype.val '' S) hsub (hSne.image _)]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hsS, rfl⟩, rfl⟩
        exact ⟨s, hsS, heq x s⟩
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨s.1, ⟨s, hsS, rfl⟩, (heq x s).symm⟩
  · rintro ⟨⟨hmono, hcomm, hassoc, hinf⟩, hlc⟩
    refine ⟨⟨hclosed, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy z hz hyz
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩, ← heq ⟨x, hx⟩ ⟨z, hz⟩]
      exact hmono ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
    · intro x hx y hy
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩, ← heq ⟨y, hy⟩ ⟨x, hx⟩, hcomm]
    · intro x hx y hy z hz
      have hxy : R x y ∈ Set.Icc a b := hclosed x hx y hy
      have hyz : R y z ∈ Set.Icc a b := hclosed y hy z hz
      have h1 : (⟨R x y, hxy⟩ : Set.Icc a b) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (heq ⟨x, hx⟩ ⟨y, hy⟩).symm
      have h2 : (⟨R y z, hyz⟩ : Set.Icc a b) = T ⟨y, hy⟩ ⟨z, hz⟩ :=
        Subtype.ext (heq ⟨y, hy⟩ ⟨z, hz⟩).symm
      rw [← heq ⟨R x y, hxy⟩ ⟨z, hz⟩, ← heq ⟨x, hx⟩ ⟨R y z, hyz⟩, h1, h2, hassoc]
    · intro x hx y hy
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩]
      exact hinf ⟨x, hx⟩ ⟨y, hy⟩
    · intro x hx V hV hVne
      let S : Set (Set.Icc a b) := { s : Set.Icc a b | s.1 ∈ V }
      have hSne : S.Nonempty := by
        obtain ⟨v, hv⟩ := hVne
        exact ⟨⟨v, hV hv⟩, hv⟩
      have hSV : Subtype.val '' S = V := by
        ext v
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact hs
        · intro hv
          exact ⟨⟨v, hV hv⟩, hv, rfl⟩
      have hs : sSup (Subtype.val '' S) ∈ Set.Icc a b := by
        rw [hSV]
        exact sup_mem_Icc hV hVne
      have h1 := hlc ⟨x, hx⟩ S hSne hs
      rw [heq] at h1
      simp only [hSV] at h1
      rw [h1]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨s.1, hsS, (heq ⟨x, hx⟩ s).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hV hv⟩, hv, heq ⟨x, hx⟩ ⟨v, hV hv⟩⟩

private lemma onLeftT_iff_icc {X : Type} [CompleteLattice X] {a b : X} (hab : a ≤ b)
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onLeftT (Set.Icc a b) b R ↔
      (Audit.A4765s28.IsTNormIcc hab T ∧ Audit.A4765s28.IsLeftContinuousIcc T) := by
  constructor
  · rintro ⟨⟨⟨_, hmono, hcomm, hassoc, _⟩, _, htop⟩, hlc⟩
    have hsub : Audit.A4765s28.IsTSubnormIcc T ∧ Audit.A4765s28.IsLeftContinuousIcc T :=
      (onLeftSub_iff_icc R T hclosed heq).mp ⟨⟨hclosed, hmono, hcomm, hassoc, by
        intro x hx y hy
        have hx' : R x y ≤ x := by
          calc R x y ≤ R x b := hmono x hx y hy b ⟨hab, le_rfl⟩ hy.2
            _ = R b x := hcomm x hx b ⟨hab, le_rfl⟩
            _ = x := htop x hx
        have hy' : R x y ≤ y := by
          calc R x y = R y x := hcomm x hx y hy
            _ ≤ R y b := hmono y hy x hx b ⟨hab, le_rfl⟩ hx.2
            _ = R b y := hcomm y hy b ⟨hab, le_rfl⟩
            _ = y := htop y hy
        exact le_inf hx' hy'⟩, hlc⟩
    refine ⟨⟨?_, hsub.1.1, hsub.1.2.1, hsub.1.2.2.1⟩, hsub.2⟩
    intro x
    apply Subtype.ext
    rw [heq]
    exact htop x.1 x.2
  · rintro ⟨⟨htop, hmono, hcomm, hassoc⟩, hlc⟩
    have hinf : ∀ x y : Set.Icc a b, (T x y).1 ≤ x.1 ⊓ y.1 := fun x y => by
      have hx : (T x y).1 ≤ x.1 := by
        calc (T x y).1 ≤ (T x ⟨b, hab, le_rfl⟩).1 := hmono x y ⟨b, hab, le_rfl⟩ y.2.2
          _ = (T ⟨b, hab, le_rfl⟩ x).1 := by rw [hcomm]
          _ = x.1 := by rw [htop]
      have hy : (T x y).1 ≤ y.1 := by
        calc (T x y).1 = (T y x).1 := by rw [hcomm]
          _ ≤ (T y ⟨b, hab, le_rfl⟩).1 := hmono y x ⟨b, hab, le_rfl⟩ x.2.2
          _ = (T ⟨b, hab, le_rfl⟩ y).1 := by rw [hcomm]
          _ = y.1 := by rw [htop]
      exact le_inf hx hy
    have hsub := (onLeftSub_iff_icc R T hclosed heq).mpr ⟨⟨hmono, hcomm, hassoc, hinf⟩, hlc⟩
    refine ⟨⟨hsub.1, ⟨hab, le_rfl⟩, ?_⟩, hsub.2⟩
    intro x hx
    rw [← heq ⟨b, hab, le_rfl⟩ ⟨x, hx⟩, htop]

private lemma fin_interval_unique {X : Type} [CompleteLattice X] {m : ℕ}
    {c : Fin (m + 2) → X} (hsm : StrictMono c) {i j : Fin (m + 1)} {x : X}
    (hi : c i.castSucc < x ∧ x ≤ c i.succ) (hj : c j.castSucc < x ∧ x ≤ c j.succ) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc := by
      show i.1 + 1 ≤ j.1
      exact hij
    exact absurd (hi.2.trans (hsm.monotone hle)) hj.1.not_ge
  · rfl
  · have hle : j.succ ≤ i.castSucc := by
      show j.1 + 1 ≤ i.1
      exact hji
    exact absurd (hj.2.trans (hsm.monotone hle)) hi.1.not_ge

theorem solution : Audit.A4765.claim_28 ↔ Audit.A4765s28.claim_1 := by
  constructor
  · intro h L _ m c hc Ti hAnn
    let cN : ℕ → L := fun j => if hj : j < m + 2 then c ⟨j, hj⟩ else ⊤
    have hcN_val : ∀ (j : ℕ) (hj : j < m + 2), cN j = c ⟨j, hj⟩ := fun j hj => dif_pos hj
    have hch : Audit.A4765.chainCuts (m + 1) cN := by
      refine ⟨Nat.succ_pos m, ?_, ?_, ?_⟩
      · exact (hcN_val 0 (Nat.zero_lt_succ _)).trans hc.2.1
      · exact (hcN_val (m + 1) (Nat.lt_succ_self _)).trans hc.2.2.1
      · intro i j hij hj
        have hi : i < m + 2 := by omega
        have hj' : j < m + 2 := by omega
        simp only [cN, hi, hj', ↓reduceDIte]
        exact hc.1 (show (⟨i, hi⟩ : Fin (m + 2)) < ⟨j, hj'⟩ from hij)
    have hlin : Audit.A4765.linearParts (m + 1) cN := by
      apply Audit.A4765.cut_linear hch
      intro i hi x
      have hi' : i < m + 2 := by omega
      simp only [cN, hi', ↓reduceDIte]
      exact (hc.2.2.2 x ⟨i, hi'⟩).symm
    let R : ℕ → Audit.A4765.Bin L := fun i x y =>
      if hi : i < m + 1 then
        if hx : x ∈ Set.Icc (c ⟨i, by omega⟩) (c ⟨i + 1, by omega⟩) then
          if hy : y ∈ Set.Icc (c ⟨i, by omega⟩) (c ⟨i + 1, by omega⟩) then
            (Ti ⟨i, hi⟩ ⟨x, hx⟩ ⟨y, hy⟩).1
          else ⊥
        else ⊥
      else ⊥
    have hR_eq : ∀ (i : Fin (m + 1)) (x y : Set.Icc (c i.castSucc) (c i.succ)),
        (Ti i x y).1 = R i.1 x.1 y.1 := by
      intro i x y
      simp only [R, i.2, ↓reduceDIte]
      have hx : x.1 ∈ Set.Icc (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩) := x.2
      have hy : y.1 ∈ Set.Icc (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩) := y.2
      simp only [hx, hy, ↓reduceDIte]
    have hR_ann : ∀ i < m + 1, Audit.A4765.onAnn (cN i) (cN (i + 1)) (R i) := by
      intro i hi
      let fi : Fin (m + 1) := ⟨i, hi⟩
      rw [hcN_val i (by omega), hcN_val (i + 1) (by omega)]
      refine ⟨?_, ?_⟩
      · intro x hx y hy
        rw [← hR_eq fi ⟨x, hx⟩ ⟨y, hy⟩]
        exact (Ti fi ⟨x, hx⟩ ⟨y, hy⟩).2
      · intro y hy
        have hle : c fi.castSucc ≤ c fi.succ := (hc.1 (show fi.castSucc < fi.succ from Nat.lt_succ_self fi.1)).le
        change R fi.1 (c fi.castSucc) y = c fi.castSucc
        rw [← hR_eq fi ⟨c fi.castSucc, le_rfl, hle⟩ ⟨y, hy⟩]
        exact hAnn fi ⟨y, hy⟩
    have hfol : Audit.A4765.follows (m + 1) cN R (Audit.A4765s28.ordinalSum c Ti) := by
      intro x y
      constructor
      · intro i hi hins
        let fi : Fin (m + 1) := ⟨i, hi⟩
        rw [hcN_val i (by omega), hcN_val (i + 1) (by omega)] at hins
        have hex : ∃ j : Fin (m + 1), (c j.castSucc < x ∧ x ≤ c j.succ) ∧ (c j.castSucc < y ∧ y ≤ c j.succ) :=
          ⟨fi, hins⟩
        unfold Audit.A4765s28.ordinalSum
        rw [dif_pos hex]
        have hch_eq : Classical.choose hex = fi :=
          fin_interval_unique hc.1 (Classical.choose_spec hex).1 hins.1
        have hx : x ∈ Set.Icc (c fi.castSucc) (c fi.succ) := ⟨hins.1.1.le, hins.1.2⟩
        have hy : y ∈ Set.Icc (c fi.castSucc) (c fi.succ) := ⟨hins.2.1.le, hins.2.2⟩
        rw [← hR_eq fi ⟨x, hx⟩ ⟨y, hy⟩]
        have hsub : ∀ (j : Fin (m + 1)) (hx' : x ∈ Set.Icc (c j.castSucc) (c j.succ))
            (hy' : y ∈ Set.Icc (c j.castSucc) (c j.succ)), j = fi →
            (Ti j ⟨x, hx'⟩ ⟨y, hy'⟩).1 = (Ti fi ⟨x, hx⟩ ⟨y, hy⟩).1 := by
          rintro _ _ _ rfl; rfl
        exact hsub _ _ _ hch_eq
      · intro hno
        have hnex : ¬ ∃ j : Fin (m + 1), (c j.castSucc < x ∧ x ≤ c j.succ) ∧ (c j.castSucc < y ∧ y ≤ c j.succ) := by
          rintro ⟨j, hj⟩
          apply hno j.1 j.2
          rw [hcN_val j.1 (by omega), hcN_val (j.1 + 1) (by omega)]
          exact hj
        unfold Audit.A4765s28.ordinalSum
        rw [dif_neg hnex]
    have hmain := h L (m + 1) cN hch hlin R hR_ann (Audit.A4765s28.ordinalSum c Ti) hfol
    have hLHS : Audit.A4765.leftT (Audit.A4765s28.ordinalSum c Ti) ↔
        (Audit.A4765s28.IsTNorm (Audit.A4765s28.ordinalSum c Ti) ∧
         Audit.A4765s28.IsLeftContinuous (Audit.A4765s28.ordinalSum c Ti)) := Iff.rfl
    rw [← hLHS, hmain]
    constructor
    · rintro ⟨hlow, htop⟩
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hlow i.1 (Nat.add_lt_add_right i.2 1)
        rw [hcN_val i.1 (by omega), hcN_val (i.1 + 1) (by omega)] at h1
        have hcl : Audit.A4765.closedOp (Set.Icc (c i.castSucc.castSucc) (c i.castSucc.succ)) (R i.1) := by
          have := (hR_ann i.1 i.castSucc.2).1
          rwa [hcN_val i.1 (by omega), hcN_val (i.1 + 1) (by omega)] at this
        exact (onLeftSub_iff_icc (R i.1) (Ti i.castSucc) hcl (hR_eq i.castSucc)).mp h1
      · have h1 := htop
        simp only [Nat.add_sub_cancel] at h1
        rw [hcN_val m (by omega), hcN_val (m + 1) (by omega)] at h1
        have hcl : Audit.A4765.closedOp (Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ)) (R m) := by
          have := (hR_ann m (Nat.lt_succ_self m)).1
          rwa [hcN_val m (by omega), hcN_val (m + 1) (by omega)] at this
        exact (onLeftT_iff_icc _ (R m) (Ti (Fin.last m)) hcl (hR_eq (Fin.last m))).mp h1
    · rintro ⟨hlow, htop⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        let fi : Fin m := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        have h1 := hlow fi
        have hcl : Audit.A4765.closedOp (Set.Icc (c fi.castSucc.castSucc) (c fi.castSucc.succ)) (R i) := by
          have := (hR_ann i (Nat.lt_of_succ_lt hi)).1
          rwa [hcN_val i (by omega), hcN_val (i + 1) (by omega)] at this
        rw [hcN_val i (by omega), hcN_val (i + 1) (by omega)]
        exact (onLeftSub_iff_icc (R i) (Ti fi.castSucc) hcl (hR_eq fi.castSucc)).mpr h1
      · simp only [Nat.add_sub_cancel]
        have hcl : Audit.A4765.closedOp (Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ)) (R m) := by
          have := (hR_ann m (Nat.lt_succ_self m)).1
          rwa [hcN_val m (by omega), hcN_val (m + 1) (by omega)] at this
        rw [hcN_val m (by omega), hcN_val (m + 1) (by omega)]
        exact (onLeftT_iff_icc _ (R m) (Ti (Fin.last m)) hcl (hR_eq (Fin.last m))).mpr htop
  · intro h X _ n c hch hlin R hAnn T hfol
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hch.1.ne'
    let cF : Fin (m + 2) → X := fun j => c j.1
    have hcF : Audit.A4765s28.IsLinearSumChain cF := by
      refine ⟨?_, hch.2.1, hch.2.2.1, ?_⟩
      · intro i j hij
        exact hch.2.2.2 i.1 j.1 hij (Nat.le_of_lt_succ j.2)
      · intro x j
        obtain ⟨k, hk, hkx1, hkx2⟩ := hlin.1 x
        rcases le_or_gt j.1 k with hjk | hkj
        · exact Or.inr ((Audit.A4765.cut_mono hch hjk hk.le).trans hkx1)
        · exact Or.inl (hkx2.trans (Audit.A4765.cut_mono hch hkj (Nat.le_of_lt_succ j.2)))
    let Ti : ∀ i : Fin (m + 1), Set.Icc (cF i.castSucc) (cF i.succ) →
        Set.Icc (cF i.castSucc) (cF i.succ) → Set.Icc (cF i.castSucc) (cF i.succ) :=
      fun i x y => ⟨R i.1 x.1 y.1, (hAnn i.1 i.2).1 x.1 x.2 y.1 y.2⟩
    have hTi_ann : ∀ i : Fin (m + 1),
        Audit.A4765s28.IsAnnihilatingIcc (hcF.1 (show i.castSucc < i.succ from Nat.lt_succ_self i.1)).le (Ti i) := by
      intro i y
      exact (hAnn i.1 i.2).2 y.1 y.2
    have hT_eq : T = Audit.A4765s28.ordinalSum cF Ti := by
      funext x y
      by_cases hex : ∃ i : Fin (m + 1),
          (cF i.castSucc < x ∧ x ≤ cF i.succ) ∧ (cF i.castSucc < y ∧ y ≤ cF i.succ)
      · unfold Audit.A4765s28.ordinalSum
        rw [dif_pos hex]
        exact (hfol x y).1 (Classical.choose hex).1 (Classical.choose hex).2 (Classical.choose_spec hex)
      · unfold Audit.A4765s28.ordinalSum
        rw [dif_neg hex]
        apply (hfol x y).2
        intro i hi hins
        exact hex ⟨⟨i, hi⟩, hins⟩
    rw [hT_eq]
    have hmain := h X m cF hcF Ti hTi_ann
    have hLHS : Audit.A4765.leftT (Audit.A4765s28.ordinalSum cF Ti) ↔
        (Audit.A4765s28.IsTNorm (Audit.A4765s28.ordinalSum cF Ti) ∧
         Audit.A4765s28.IsLeftContinuous (Audit.A4765s28.ordinalSum cF Ti)) := Iff.rfl
    rw [hLHS, hmain]
    constructor
    · rintro ⟨hlow, htop⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        let fi : Fin m := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        exact (onLeftSub_iff_icc (R i) (Ti fi.castSucc) (hAnn i (Nat.lt_of_succ_lt hi)).1
          (fun _ _ => rfl)).mpr (hlow fi)
      · change Audit.A4765.onLeftT (Set.Icc (c m) (c (m + 1))) (c (m + 1)) (R m)
        exact (onLeftT_iff_icc _ (R m) (Ti (Fin.last m)) (hAnn m (Nat.lt_succ_self m)).1
          (fun _ _ => rfl)).mpr htop
    · rintro ⟨hlow, htop⟩
      refine ⟨fun i => ?_, ?_⟩
      · exact (onLeftSub_iff_icc (R i.1) (Ti i.castSucc) (hAnn i.1 i.castSucc.2).1
          (fun _ _ => rfl)).mp (hlow i.1 (Nat.add_lt_add_right i.2 1))
      · change Audit.A4765.onLeftT (Set.Icc (c m) (c (m + 1))) (c (m + 1)) (R m) at htop
        exact (onLeftT_iff_icc _ (R m) (Ti (Fin.last m)) (hAnn m (Nat.lt_succ_self m)).1
          (fun _ _ => rfl)).mp htop

end Sub.S6807
