import Audit.A4253
import Audit.A4253s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6423

open scoped Classical

private lemma induced_card_eq {n : ℕ} (H : Multiset (Finset (Fin n))) (A : Finset (Fin n)) :
    (Audit.A4253.bmsInduced H A).card = Audit.A4253s19.inducedMultiEdges H A := by
  unfold Audit.A4253.bmsInduced Audit.A4253s19.inducedMultiEdges
  congr 1

private lemma maxDegree_le_iff {n : ℕ} (H : Multiset (Finset (Fin n))) (l : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    (Audit.A4253.bmsMaximumDegree H l : ℝ) ≤ B ↔
      ∀ T : Finset (Fin n), T.card = l → (Audit.A4253s19.multiDeg H T : ℝ) ≤ B := by
  have hdeg_eq : ∀ T : Finset (Fin n),
      (H.filter (fun e => T ⊆ e)).card = Audit.A4253s19.multiDeg H T := by
    intro T
    unfold Audit.A4253s19.multiDeg
    congr 1
  unfold Audit.A4253.bmsMaximumDegree
  constructor
  · intro h T hT
    have hmem : T ∈ (Finset.univ : Finset (Fin n)).powersetCard l :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
    have hle : (H.filter (fun e => T ⊆ e)).card ≤
        ((Finset.univ : Finset (Fin n)).powersetCard l).sup
          (fun I => (H.filter (fun e => I ⊆ e)).card) :=
      Finset.le_sup (f := fun I => (H.filter (fun e => I ⊆ e)).card) hmem
    have hleR : ((H.filter (fun e => T ⊆ e)).card : ℝ) ≤
        ((((Finset.univ : Finset (Fin n)).powersetCard l).sup
          (fun I => (H.filter (fun e => I ⊆ e)).card) : ℕ) : ℝ) := by exact_mod_cast hle
    have hEq := hdeg_eq T
    have hEq' : (Audit.A4253s19.multiDeg H T : ℝ) = ((H.filter (fun e => T ⊆ e)).card : ℝ) := by
      exact_mod_cast hEq.symm
    rw [hEq']
    exact hleR.trans h
  · intro h
    by_cases hne : ((Finset.univ : Finset (Fin n)).powersetCard l).Nonempty
    · obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup _ hne
        (fun I => (H.filter (fun e => I ⊆ e)).card)
      rw [hmax]
      have hTcard : T.card = l := (Finset.mem_powersetCard.mp hT).2
      have hEq : ((H.filter (fun e => T ⊆ e)).card : ℝ) = (Audit.A4253s19.multiDeg H T : ℝ) := by
        exact_mod_cast hdeg_eq T
      rw [hEq]
      exact h T hTcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      simpa using hB

private lemma mainConclusion_iff (k : ℕ) (c ε C : ℝ) (hc : 0 < c) :
    (∀ n : ℕ, 0 < n → ∀ H : Audit.A4253.BMSGraph n, Audit.A4253.bmsUniform k H →
      ∀ F : Set (Finset (Fin n)), (∀ ⦃A B⦄, A ∈ F → A ⊆ B → B ∈ F) →
        (∀ A ∈ F, ε * n ≤ (A.card : ℝ)) →
        (∀ A ∈ F, ε * H.card ≤ ((Audit.A4253.bmsInduced H A).card : ℝ)) →
        ∀ p : ℝ, 0 < p → p < 1 → Audit.A4253.bmsCodegreeBound k H c p →
          ∃ S : Finset (Finset (Fin n)), (∀ s ∈ S, (s.card : ℝ) ≤ C * p * n) ∧
            ∃ f : {s // s ∈ S} → {A // A ∉ F},
              ∃ g : {I // Audit.A4253.bmsIndependent H I} → {s // s ∈ S},
                ∀ I, (g I).val ⊆ I.val ∧ I.val \ (g I).val ⊆ (f (g I)).val) ↔
      Audit.A4253s19.MainThmConclusion k c ε C := by
  constructor
  · intro h n hn E hUnif F hInc hCard hDens p hp0 hp1 hDeg
    have hDens' : ∀ A ∈ F, ε * E.card ≤ ((Audit.A4253.bmsInduced E A).card : ℝ) := fun A hA => by
      rw [induced_card_eq]; exact hDens A hA
    have hCodeg : Audit.A4253.bmsCodegreeBound k E c p := fun l hl1 hlk => by
      have hB : 0 ≤ c * p ^ (l - 1) * ((E.card : ℝ) / n) := by positivity
      exact (maxDegree_le_iff E l hB).mpr (hDeg l hl1 hlk)
    obtain ⟨S, hS, f, g, hfg⟩ := h n hn E hUnif F (fun _ _ hA hsub => hInc _ _ hA hsub)
      hCard hDens' p hp0 hp1 hCodeg
    let f' : Finset (Fin n) → Finset (Fin n) := fun s => if hs : s ∈ S then (f ⟨s, hs⟩).1 else ∅
    let g' : Finset (Fin n) → Finset (Fin n) := fun I =>
      if hI : Audit.A4253.bmsIndependent E I then (g ⟨I, hI⟩).1 else ∅
    refine ⟨S, f', g', hS, fun s hs => ?_, fun I hI => ?_⟩
    · dsimp only [f']
      rw [dite_eq_left hs]
      exact (f ⟨s, hs⟩).2
    · have hI' : Audit.A4253.bmsIndependent E I := hI
      have hgI : g' I = (g ⟨I, hI'⟩).1 := by dsimp only [g']; rw [dite_eq_left hI']
      have hgMem : g' I ∈ S := hgI ▸ (g ⟨I, hI'⟩).2
      have hfgI := hfg ⟨I, hI'⟩
      refine ⟨hgMem, by rw [hgI]; exact hfgI.1, ?_⟩
      have hfEq : f' (g' I) = (f (g ⟨I, hI'⟩)).1 := by
        dsimp only [f']
        rw [dite_eq_left hgMem]
        exact congrArg (fun x => (f x).1) (Subtype.ext hgI)
      rw [hfEq, hgI]
      exact hfgI.2
  · intro h n hn E hUnif F hInc hCard hDens p hp0 hp1 hCodeg
    have hDens' : ∀ A ∈ F, ε * (E.card : ℝ) ≤ (Audit.A4253s19.inducedMultiEdges E A : ℝ) :=
      fun A hA => by rw [← induced_card_eq]; exact hDens A hA
    have hDeg : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin n), T.card = l →
        (Audit.A4253s19.multiDeg E T : ℝ) ≤ c * p ^ (l - 1) * ((E.card : ℝ) / (n : ℝ)) := by
      intro l hl1 hlk
      have hB : 0 ≤ c * p ^ (l - 1) * ((E.card : ℝ) / n) := by positivity
      exact (maxDegree_le_iff E l hB).mp (hCodeg l hl1 hlk)
    obtain ⟨S, f, g, hS, hf, hg⟩ := h n hn E hUnif F (fun _ _ hA hsub => hInc hA hsub)
      hCard hDens' p hp0 hp1 hDeg
    refine ⟨S, hS, fun ⟨s, hs⟩ => ⟨f s, hf s hs⟩, fun ⟨I, hI⟩ => ⟨g I, (hg I hI).1⟩, fun ⟨I, hI⟩ => ?_⟩
    exact ⟨(hg I hI).2.1, (hg I hI).2.2⟩

theorem solution : Audit.A4253.claim_19 ↔ Audit.A4253s19.claim_1 := by
  constructor
  · intro h k c hc
    obtain ⟨A, B, hA, hB, hε⟩ := h k c hc
    refine ⟨A, B, hA, hB, fun ε hε0 hε1 => ?_⟩
    obtain ⟨C, hC, hCle, hMain⟩ := hε ε hε0 hε1
    exact ⟨C, hC, hCle, (mainConclusion_iff k c ε C hc).mp hMain⟩
  · intro h k c hc
    obtain ⟨A, B, hA, hB, hε⟩ := h k c hc
    refine ⟨A, B, hA, hB, fun ε hε0 hε1 => ?_⟩
    obtain ⟨C, hC, hCle, hMain⟩ := hε ε hε0 hε1
    exact ⟨C, hC, hCle, (mainConclusion_iff k c ε C hc).mpr hMain⟩

end Sub.S6423
