import Audit.A4765
import Audit.A4765s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6810

open scoped Classical

private lemma fin_interval_unique {X : Type} [CompleteLattice X] {m : ℕ}
    {c : Fin (m + 2) → X} (hsm : StrictMono c) {i j : Fin (m + 1)} {x : X}
    (hi : c i.castSucc < x ∧ x ≤ c i.succ) (hj : c j.castSucc < x ∧ x ≤ c j.succ) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc := hij
    exact absurd (hi.2.trans (hsm.monotone hle)) hj.1.not_ge
  · rfl
  · have hle : j.succ ≤ i.castSucc := hji
    exact absurd (hj.2.trans (hsm.monotone hle)) hi.1.not_ge

theorem solution : Audit.A4765.claim_30 ↔ Audit.A4765s30.claim_1 := by
  constructor
  · intro h L _ m c hc Ti hAnn hT hLC i x y
    let cN : ℕ → L := fun j => if hj : j < m + 2 then c ⟨j, hj⟩ else ⊤
    have hcN_val : ∀ (j : ℕ) (hj : j < m + 2), cN j = c ⟨j, hj⟩ := fun j hj => dif_pos hj
    have hch : Audit.A4765.chainCuts (m + 1) cN := by
      refine ⟨Nat.succ_pos m, ?_, ?_, ?_⟩
      · exact (hcN_val 0 (Nat.zero_lt_succ _)).trans hc.2.1
      · exact (hcN_val (m + 1) (Nat.lt_succ_self _)).trans hc.2.2.1
      · intro a b hab hb
        have ha : a < m + 2 := by omega
        have hb' : b < m + 2 := by omega
        simp only [cN, ha, hb', ↓reduceDIte]
        exact hc.1 (show (⟨a, ha⟩ : Fin (m + 2)) < ⟨b, hb'⟩ from hab)
    have hlin : Audit.A4765.linearParts (m + 1) cN := by
      apply Audit.A4765.cut_linear hch
      intro j hj z
      have hj' : j < m + 2 := by omega
      simp only [cN, hj', ↓reduceDIte]
      exact (hc.2.2.2 z ⟨j, hj'⟩).symm
    let R : ℕ → Audit.A4765.Bin L := fun j u v =>
      if hj : j < m + 1 then
        if hu : u ∈ Set.Icc (c ⟨j, by omega⟩) (c ⟨j + 1, by omega⟩) then
          if hv : v ∈ Set.Icc (c ⟨j, by omega⟩) (c ⟨j + 1, by omega⟩) then
            (Ti ⟨j, hj⟩ ⟨u, hu⟩ ⟨v, hv⟩).1
          else ⊥
        else ⊥
      else ⊥
    have hR_eq : ∀ (j : Fin (m + 1)) (u v : Set.Icc (c j.castSucc) (c j.succ)),
        (Ti j u v).1 = R j.1 u.1 v.1 := by
      intro j u v
      simp only [R, j.2, ↓reduceDIte]
      have hu : u.1 ∈ Set.Icc (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩) := u.2
      have hv : v.1 ∈ Set.Icc (c ⟨j.1, by omega⟩) (c ⟨j.1 + 1, by omega⟩) := v.2
      simp only [hu, hv, ↓reduceDIte]
    have hR_ann : ∀ j < m + 1, Audit.A4765.onAnn (cN j) (cN (j + 1)) (R j) := by
      intro j hj
      let fj : Fin (m + 1) := ⟨j, hj⟩
      rw [hcN_val j (by omega), hcN_val (j + 1) (by omega)]
      refine ⟨?_, ?_⟩
      · intro u hu v hv
        rw [← hR_eq fj ⟨u, hu⟩ ⟨v, hv⟩]
        exact (Ti fj ⟨u, hu⟩ ⟨v, hv⟩).2
      · intro v hv
        have hle : c fj.castSucc ≤ c fj.succ :=
          (hc.1 (show fj.castSucc < fj.succ from Nat.lt_succ_self fj.1)).le
        change R fj.1 (c fj.castSucc) v = c fj.castSucc
        rw [← hR_eq fj ⟨c fj.castSucc, le_rfl, hle⟩ ⟨v, hv⟩]
        exact hAnn fj ⟨v, hv⟩
    have hfol : Audit.A4765.follows (m + 1) cN R (Audit.A4765s30.ordinalSum c Ti) := by
      intro u v
      constructor
      · intro j hj hins
        let fj : Fin (m + 1) := ⟨j, hj⟩
        rw [hcN_val j (by omega), hcN_val (j + 1) (by omega)] at hins
        have hex : ∃ k : Fin (m + 1),
            (c k.castSucc < u ∧ u ≤ c k.succ) ∧ (c k.castSucc < v ∧ v ≤ c k.succ) :=
          ⟨fj, hins⟩
        unfold Audit.A4765s30.ordinalSum
        rw [dif_pos hex]
        have hch_eq : Classical.choose hex = fj :=
          fin_interval_unique hc.1 (Classical.choose_spec hex).1 hins.1
        have hu : u ∈ Set.Icc (c fj.castSucc) (c fj.succ) := ⟨hins.1.1.le, hins.1.2⟩
        have hv : v ∈ Set.Icc (c fj.castSucc) (c fj.succ) := ⟨hins.2.1.le, hins.2.2⟩
        rw [← hR_eq fj ⟨u, hu⟩ ⟨v, hv⟩]
        have hsub : ∀ (k : Fin (m + 1)) (hu' : u ∈ Set.Icc (c k.castSucc) (c k.succ))
            (hv' : v ∈ Set.Icc (c k.castSucc) (c k.succ)), k = fj →
            (Ti k ⟨u, hu'⟩ ⟨v, hv'⟩).1 = (Ti fj ⟨u, hu⟩ ⟨v, hv⟩).1 := by
          rintro _ _ _ rfl; rfl
        exact hsub _ _ _ hch_eq
      · intro hno
        have hnex : ¬ ∃ k : Fin (m + 1),
            (c k.castSucc < u ∧ u ≤ c k.succ) ∧ (c k.castSucc < v ∧ v ≤ c k.succ) := by
          rintro ⟨k, hk⟩
          apply hno k.1 k.2
          rw [hcN_val k.1 (by omega), hcN_val (k.1 + 1) (by omega)]
          exact hk
        unfold Audit.A4765s30.ordinalSum
        rw [dif_neg hnex]
    have hres := h L (m + 1) cN hch hlin R hR_ann (Audit.A4765s30.ordinalSum c Ti) hfol ⟨hT, hLC⟩
      i.1 i.2 x.1 (by rw [hcN_val i.1 (by omega), hcN_val (i.1 + 1) (by omega)]; exact x.2)
      y.1 (by rw [hcN_val i.1 (by omega), hcN_val (i.1 + 1) (by omega)]; exact y.2)
    rw [hR_eq i x y, hres, hcN_val i.1 (by omega), hcN_val (i.1 + 1) (by omega)]
    have hcond : Audit.A4765.inside (c i.castSucc) (c i.succ) x.1 y.1 ↔
        (c i.castSucc < x.1 ∧ c i.castSucc < y.1) := by
      simp only [Audit.A4765.inside, Set.mem_Ioc, x.2.2, y.2.2, and_true]
    change (if Audit.A4765.inside (c i.castSucc) (c i.succ) x.1 y.1 then
        Audit.A4765s30.ordinalSum c Ti x.1 y.1 else c i.castSucc) = _
    rw [hcond]
    split_ifs <;> rfl
  · intro h X _ n c hch hlin R hAnn T hfol hLT i hi x hx y hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hch.1.ne'
    let cF : Fin (m + 2) → X := fun j => c j.1
    have hcF : Audit.A4765s30.IsLinearSumChain cF := by
      refine ⟨?_, hch.2.1, hch.2.2.1, ?_⟩
      · intro a b hab
        exact hch.2.2.2 a.1 b.1 hab (Nat.le_of_lt_succ b.2)
      · intro z j
        obtain ⟨k, hk, hkz1, hkz2⟩ := hlin.1 z
        rcases le_or_gt j.1 k with hjk | hkj
        · exact Or.inr ((Audit.A4765.cut_mono hch hjk hk.le).trans hkz1)
        · exact Or.inl (hkz2.trans (Audit.A4765.cut_mono hch hkj (Nat.le_of_lt_succ j.2)))
    let Ti : ∀ j : Fin (m + 1), Set.Icc (cF j.castSucc) (cF j.succ) →
        Set.Icc (cF j.castSucc) (cF j.succ) → Set.Icc (cF j.castSucc) (cF j.succ) :=
      fun j u v => ⟨R j.1 u.1 v.1, (hAnn j.1 j.2).1 u.1 u.2 v.1 v.2⟩
    have hTi_ann : ∀ j : Fin (m + 1),
        Audit.A4765s30.IsAnnihilatingIcc (hcF.1 (show j.castSucc < j.succ from Nat.lt_succ_self j.1)).le (Ti j) := by
      intro j v
      exact (hAnn j.1 j.2).2 v.1 v.2
    have hT_eq : T = Audit.A4765s30.ordinalSum cF Ti := by
      funext u v
      by_cases hex : ∃ j : Fin (m + 1),
          (cF j.castSucc < u ∧ u ≤ cF j.succ) ∧ (cF j.castSucc < v ∧ v ≤ cF j.succ)
      · unfold Audit.A4765s30.ordinalSum
        rw [dif_pos hex]
        exact (hfol u v).1 (Classical.choose hex).1 (Classical.choose hex).2 (Classical.choose_spec hex)
      · unfold Audit.A4765s30.ordinalSum
        rw [dif_neg hex]
        apply (hfol u v).2
        intro j hj hins
        exact hex ⟨⟨j, hj⟩, hins⟩
    rw [hT_eq] at hLT ⊢
    have hres := h X m cF hcF Ti hTi_ann hLT.1 hLT.2 ⟨i, hi⟩ ⟨x, hx⟩ ⟨y, hy⟩
    change R i x y = (if c i < x ∧ c i < y then
      Audit.A4765s30.ordinalSum cF Ti x y else c i) at hres
    rw [hres]
    have hcond : Audit.A4765.inside (c i) (c (i + 1)) x y ↔ (c i < x ∧ c i < y) := by
      simp only [Audit.A4765.inside, Set.mem_Ioc, hx.2, hy.2, and_true]
    rw [hcond]
    split_ifs <;> rfl

end Sub.S6810
