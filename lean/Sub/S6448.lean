import Audit.A4253
import Audit.A4253s45

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6448

open scoped Classical

private lemma induced_card_eq {v : ℕ} (H : Multiset (Finset (Fin v))) (U : Finset (Fin v)) :
    (Audit.A4253.bmsInduced H U).card = Audit.A4253s45.inducedMultiEdges H U := by
  unfold Audit.A4253.bmsInduced Audit.A4253s45.inducedMultiEdges
  congr 1

private lemma maxDegree_le_iff {v : ℕ} (H : Multiset (Finset (Fin v))) (l : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    (Audit.A4253.bmsMaximumDegree H l : ℝ) ≤ B ↔
      ∀ T : Finset (Fin v), T.card = l → (Audit.A4253s45.multiDeg H T : ℝ) ≤ B := by
  have hdeg_eq : ∀ T : Finset (Fin v),
      (H.filter (fun e => T ⊆ e)).card = Audit.A4253s45.multiDeg H T := by
    intro T
    unfold Audit.A4253s45.multiDeg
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
    have hEq' : (Audit.A4253s45.multiDeg H T : ℝ) = ((H.filter (fun e => T ⊆ e)).card : ℝ) := by
      exact_mod_cast (hdeg_eq T).symm
    rw [hEq']
    exact hleR.trans h
  · intro h
    by_cases hne : ((Finset.univ : Finset (Fin v)).powersetCard l).Nonempty
    · obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup _ hne
        (fun I => (H.filter (fun e => I ⊆ e)).card)
      rw [hmax]
      have hTcard : T.card = l := (Finset.mem_powersetCard.mp hT).2
      have hEq : ((H.filter (fun e => T ⊆ e)).card : ℝ) = (Audit.A4253s45.multiDeg H T : ℝ) := by
        exact_mod_cast hdeg_eq T
      rw [hEq]
      exact h T hTcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      simpa using hB

private lemma bernoulli_eq {v : ℕ} (q : ℝ) (P Q : Finset (Fin v) → Prop)
    (hPQ : ∀ U : Finset (Fin v), P U ↔ Q U) (dec : DecidablePred P) :
    (∑ U ∈ (Finset.univ : Finset (Fin v)).powerset,
      @ite ℝ (P U) (dec U) (q ^ U.card * (1 - q) ^ (v - U.card)) 0) =
      Audit.A4253s45.probSubset v q Q := by
  unfold Audit.A4253s45.probSubset
  have hpow : (Finset.univ : Finset (Fin v)).powerset = Finset.univ := by
    ext U
    simp
  rw [hpow]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hP : P U
  · have hQ : Q U := (hPQ U).mp hP
    rw [ite_eq_left hP, ite_eq_left hQ]
  · have hQ : ¬ Q U := fun h => hP ((hPQ U).mpr h)
    rw [ite_eq_right hP, ite_eq_right hQ]

private lemma stable_iff (v : ℕ → ℕ) (H : ∀ n : ℕ, Multiset (Finset (Fin (v n)))) (α : ℝ)
    (B : ∀ n : ℕ, Set (Finset (Fin (v n)))) :
    (∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ U : Finset (Fin (v n)), (α - ε) * (v n : ℝ) ≤ (U.card : ℝ) →
        ε * ((H n).card : ℝ) ≤ ((Audit.A4253.bmsInduced (H n) U).card : ℝ) ∨
          ∃ D ∈ B n, ((U \ D).card : ℝ) ≤ δ * (v n : ℝ)) ↔
      Audit.A4253s45.IsAlphaBStable v H α B := by
  unfold Audit.A4253s45.IsAlphaBStable
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, N, hN⟩ := h δ hδ
    refine ⟨ε, hε, N, fun n hn U hU => ?_⟩
    rw [← induced_card_eq]
    exact hN n hn U hU
  · intro h δ hδ
    obtain ⟨ε, hε, N, hN⟩ := h δ hδ
    refine ⟨ε, hε, N, fun n hn U hU => ?_⟩
    rw [induced_card_eq]
    exact hN n hn U hU

theorem solution : Audit.A4253.claim_45 ↔ Audit.A4253s45.claim_1 := by
  constructor
  · intro h k v hv H hUnif α hα0 hα1 c hc p hp hDeg B hStable δ hδ
    have hDeg' : ∀ᶠ n in Filter.atTop, Audit.A4253.bmsCodegreeBound k (H n) c (p n) := by
      filter_upwards [hDeg] with n hn l hl1 hlk
      have hpn : 0 ≤ p n := (hp n).1
      have hB : 0 ≤ c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by positivity
      exact (maxDegree_le_iff (H n) l hB).mpr (hn l hl1 hlk)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hDeg'
    let v' : ℕ → ℕ := fun n => v (n + N₀)
    let H' : ∀ n : ℕ, Audit.A4253.BMSGraph (v' n) := fun n => H (n + N₀)
    let p' : ℕ → ℝ := fun n => p (n + N₀)
    let B' : ∀ n : ℕ, Set (Finset (Fin (v' n))) := fun n => B (n + N₀)
    have hStable' : ∀ δ' : ℝ, 0 < δ' → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∀ U : Finset (Fin (v' n)), (α - ε) * (v' n : ℝ) ≤ (U.card : ℝ) →
          ε * ((H' n).card : ℝ) ≤ ((Audit.A4253.bmsInduced (H' n) U).card : ℝ) ∨
            ∃ D ∈ B' n, ((U \ D).card : ℝ) ≤ δ' * (v' n : ℝ) := by
      intro δ' hδ'
      obtain ⟨ε, hε, N, hN⟩ := (stable_iff v H α B).mpr hStable δ' hδ'
      exact ⟨ε, hε, N, fun n hn => hN (n + N₀) (le_trans hn (Nat.le_add_right n N₀))⟩
    obtain ⟨ε, C, hε, hC, hq⟩ := h k v' H' (fun n => hv (n + N₀)) (fun n => hUnif (n + N₀))
      α c hα0 hα1 hc p' (fun n => hp (n + N₀))
      (fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)) B' hStable' δ hδ
    refine ⟨ε, hε, C, hC, fun q hqProb hCq hqv => ?_⟩
    let q' : ℕ → ℝ := fun n => q (n + N₀)
    have hCq' : ∀ᶠ n in Filter.atTop, C * p' n ≤ q' n :=
      (Filter.tendsto_add_atTop_nat N₀).eventually hCq
    have hqv' : Filter.Tendsto (fun n => q' n * (v' n : ℝ)) Filter.atTop Filter.atTop :=
      hqv.comp (Filter.tendsto_add_atTop_nat N₀)
    have hLim := hq q' (fun n => hqProb (n + N₀)) hCq' hqv'
    have hLim' : Filter.Tendsto
        (fun n => Audit.A4253s45.probSubset (v (n + N₀)) (q (n + N₀))
          (fun W => ∀ I : Finset (Fin (v (n + N₀))), I ⊆ W →
            Audit.A4253s45.IsIndepHyper (H (n + N₀)) I →
            (α - ε) * q (n + N₀) * (v (n + N₀) : ℝ) ≤ (I.card : ℝ) →
            ∃ D ∈ B (n + N₀), ((I \ D).card : ℝ) < δ * q (n + N₀) * (v (n + N₀) : ℝ)))
        Filter.atTop (nhds 1) :=
      (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 1))
        (funext fun n => bernoulli_eq (q (n + N₀)) _ _ (fun _ => Iff.rfl) _)).mp hLim
    exact (Filter.tendsto_add_atTop_iff_nat N₀).mp hLim'
  · intro h k v H hv hUnif α c hα0 hα1 hc p hp hDeg B hStable δ hδ
    have hDeg' : ∀ᶠ n in Filter.atTop,
        ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin (v n)), T.card = l →
          (Audit.A4253s45.multiDeg (H n) T : ℝ) ≤
            c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by
      refine Filter.Eventually.of_forall fun n l hl1 hlk => ?_
      have hpn : 0 ≤ p n := (hp n).1
      have hB : 0 ≤ c * (p n) ^ (l - 1) * (((H n).card : ℝ) / (v n : ℝ)) := by positivity
      exact (maxDegree_le_iff (H n) l hB).mp (hDeg n l hl1 hlk)
    obtain ⟨ε, hε, C, hC, hq⟩ := h k v hv H hUnif α hα0 hα1 c hc p hp hDeg' B
      ((stable_iff v H α B).mp hStable) δ hδ
    refine ⟨ε, C, hε, hC, fun q hqProb hCq hqv => ?_⟩
    have hLim := hq q hqProb hCq hqv
    exact (congrArg (fun f => Filter.Tendsto f Filter.atTop (nhds 1))
      (funext fun n => bernoulli_eq (q n) _ _ (fun _ => Iff.rfl) _)).mpr hLim

end Sub.S6448
