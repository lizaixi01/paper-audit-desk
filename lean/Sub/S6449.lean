import Audit.A4253
import Audit.A4253s44

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6449

open scoped Classical

private lemma induced_card_eq {v : ℕ} (H : Multiset (Finset (Fin v))) (U : Finset (Fin v)) :
    (Audit.A4253.bmsInduced H U).card = Audit.A4253s44.inducedMultiEdges H U := by
  unfold Audit.A4253.bmsInduced Audit.A4253s44.inducedMultiEdges
  congr 1

private lemma maxDegree_le_iff {v : ℕ} (H : Multiset (Finset (Fin v))) (l : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    (Audit.A4253.bmsMaximumDegree H l : ℝ) ≤ B ↔
      ∀ T : Finset (Fin v), T.card = l → (Audit.A4253s44.multiDeg H T : ℝ) ≤ B := by
  have hdeg_eq : ∀ T : Finset (Fin v),
      (H.filter (fun e => T ⊆ e)).card = Audit.A4253s44.multiDeg H T := by
    intro T
    unfold Audit.A4253s44.multiDeg
    congr 1
  unfold Audit.A4253.bmsMaximumDegree
  constructor
  · intro h T hT
    have hmem : T ∈ (Finset.univ : Finset (Fin v)).powersetCard l :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
    have hle : (H.filter (fun e => T ⊆ e)).card ≤
        ((Finset.univ : Finset (Fin v)).powersetCard l).sup
          (fun I => (H.filter (fun e => I ⊆ e)).card) :=
      Finset.le_sup (f := fun I => (H.filter (fun e => I ⊆ e)).card) hmem
    have hleR : ((H.filter (fun e => T ⊆ e)).card : ℝ) ≤
        ((((Finset.univ : Finset (Fin v)).powersetCard l).sup
          (fun I => (H.filter (fun e => I ⊆ e)).card) : ℕ) : ℝ) := by exact_mod_cast hle
    have hEq' : (Audit.A4253s44.multiDeg H T : ℝ) = ((H.filter (fun e => T ⊆ e)).card : ℝ) := by
      exact_mod_cast (hdeg_eq T).symm
    rw [hEq']
    exact hleR.trans h
  · intro h
    by_cases hne : ((Finset.univ : Finset (Fin v)).powersetCard l).Nonempty
    · obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup _ hne
        (fun I => (H.filter (fun e => I ⊆ e)).card)
      rw [hmax]
      have hTcard : T.card = l := (Finset.mem_powersetCard.mp hT).2
      have hEq : ((H.filter (fun e => T ⊆ e)).card : ℝ) = (Audit.A4253s44.multiDeg H T : ℝ) := by
        exact_mod_cast hdeg_eq T
      rw [hEq]
      exact h T hTcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      simpa using hB

private lemma indepCount_eq {v : ℕ} (H : Multiset (Finset (Fin v))) (m : ℕ)
    (dec : DecidablePred (fun I : Finset (Fin v) => Audit.A4253.bmsIndependent H I ∧ True)) :
    (@Finset.filter _ _ dec ((Finset.univ : Finset (Fin v)).powersetCard m)).card =
      Audit.A4253s44.indepCount H m := by
  unfold Audit.A4253s44.indepCount
  congr 1
  ext I
  simp [Audit.A4253.bmsIndependent, Audit.A4253s44.IsIndepHyper]

private lemma indepCount_le_iff {v : ℕ} (H : Multiset (Finset (Fin v))) (m k : ℕ)
    (dec : DecidablePred (fun I : Finset (Fin v) => Audit.A4253.bmsIndependent H I ∧ True)) :
    (@Finset.filter _ _ dec ((Finset.univ : Finset (Fin v)).powersetCard m)).card ≤ k ↔
      Audit.A4253s44.indepCount H m ≤ k := by
  rw [indepCount_eq H m dec]

private lemma alphaDense_iff (v : ℕ → ℕ) (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))) (α : ℝ) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ U : Finset (Fin (v n)), (α + δ) * (v n : ℝ) ≤ (U.card : ℝ) →
        ε * ((H n).card : ℝ) ≤ ((Audit.A4253.bmsInduced (H n) U).card : ℝ)) ↔
      Audit.A4253s44.IsAlphaDense v H α := by
  unfold Audit.A4253s44.IsAlphaDense
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, N, hN⟩ := h δ hδ
    exact ⟨ε, hε, N, fun n hn U hU => by rw [← induced_card_eq]; exact hN n hn U hU⟩
  · intro h δ hδ
    obtain ⟨ε, hε, N, hN⟩ := h δ hδ
    exact ⟨ε, hε, N, fun n hn U hU => by rw [induced_card_eq]; exact hN n hn U hU⟩

theorem solution : Audit.A4253.claim_44 ↔ Audit.A4253s44.claim_1 := by
  constructor
  · intro h k v hv H hUnif α hα0 hα1 c hc p hp hDeg hDense δ hδ
    have hDeg' : ∀ᶠ n in Filter.atTop, Audit.A4253.bmsCodegreeBound k (H n) c (p n) := by
      filter_upwards [hDeg] with n hn l hl1 hlk
      have hpn : 0 ≤ p n := (hp n).1
      have hB : 0 ≤ c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by positivity
      exact (maxDegree_le_iff (H n) l hB).mpr (hn l hl1 hlk)
    obtain ⟨C, hC, N, hN⟩ := h k v H hv hUnif α c hα0 hα1 hc p hp hDeg'
      ((alphaDense_iff v H α).mpr hDense) δ hδ
    refine ⟨C, hC, N, fun n hn m hm => ?_⟩
    exact (indepCount_le_iff (H n) m (Nat.choose ⌊(α + δ) * (v n : ℝ)⌋₊ m) _).mp (hN n hn m hm)
  · intro h k v H hv hUnif α c hα0 hα1 hc p hp hDeg hDense δ hδ
    have hDeg' : ∀ᶠ n in Filter.atTop,
        ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin (v n)), T.card = l →
          (Audit.A4253s44.multiDeg (H n) T : ℝ) ≤
            c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by
      filter_upwards [hDeg] with n hn l hl1 hlk
      have hpn : 0 ≤ p n := (hp n).1
      have hB : 0 ≤ c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by positivity
      exact (maxDegree_le_iff (H n) l hB).mp (hn l hl1 hlk)
    obtain ⟨C, hC, N, hN⟩ := h k v hv H hUnif α hα0 hα1 c hc p hp hDeg'
      ((alphaDense_iff v H α).mp hDense) δ hδ
    refine ⟨C, hC, N, fun n hn m hm => ?_⟩
    exact (indepCount_le_iff (H n) m (Nat.choose ⌊(α + δ) * (v n : ℝ)⌋₊ m) _).mpr (hN n hn m hm)

end Sub.S6449
