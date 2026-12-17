import Audit.A4253
import Audit.A4253s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6461

open scoped Classical

private lemma maxDegree_le_iff {n : ℕ} (H : Multiset (Finset (Fin n))) (l : ℕ) {B : ℝ}
    (hB : 0 ≤ B) :
    (Audit.A4253.bmsMaximumDegree H l : ℝ) ≤ B ↔
      ∀ T : Finset (Fin n), T.card = l → (Audit.A4253s20.multiDeg H T : ℝ) ≤ B := by
  have hdeg_eq : ∀ T : Finset (Fin n),
      (H.filter (fun e => T ⊆ e)).card = Audit.A4253s20.multiDeg H T := by
    intro T
    unfold Audit.A4253s20.multiDeg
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
    have hEq' : (Audit.A4253s20.multiDeg H T : ℝ) = ((H.filter (fun e => T ⊆ e)).card : ℝ) := by
      exact_mod_cast (hdeg_eq T).symm
    rw [hEq']
    exact hleR.trans h
  · intro h
    by_cases hne : ((Finset.univ : Finset (Fin n)).powersetCard l).Nonempty
    · obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup _ hne
        (fun I => (H.filter (fun e => I ⊆ e)).card)
      rw [hmax]
      have hTcard : T.card = l := (Finset.mem_powersetCard.mp hT).2
      have hEq : ((H.filter (fun e => T ⊆ e)).card : ℝ) = (Audit.A4253s20.multiDeg H T : ℝ) := by
        exact_mod_cast hdeg_eq T
      rw [hEq]
      exact h T hTcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      simpa using hB

private lemma extend_from_subtypes {n : ℕ} (E : Multiset (Finset (Fin n))) (B δ : ℝ)
    (S : Finset (Finset (Fin n))) (hS : ∀ s ∈ S, (s.card : ℝ) ≤ B)
    (f : {s // s ∈ S} → Finset (Fin n))
    (g : {I // Audit.A4253.bmsIndependent E I} → {s // s ∈ S})
    (hcov : ∀ I, (g I).val ⊆ I.val ∧ I.val ⊆ f (g I) ∪ (g I).val ∧
      ((f (g I)).card : ℝ) ≤ (1 - δ) * (n : ℝ))
    (hcons : ∀ I I', (g I).val ⊆ I'.val → (g I').val ⊆ I.val → g I = g I') :
    ∃ (Sfam : Finset (Finset (Fin n)))
      (f₀ : Finset (Fin n) → Finset (Fin n))
      (g₀ : Finset (Fin n) → Finset (Fin n)),
      (∀ s ∈ Sfam, (s.card : ℝ) ≤ B) ∧
      (∀ I : Finset (Fin n), Audit.A4253s20.IsIndepHyper E I →
        g₀ I ∈ Sfam ∧ g₀ I ⊆ I ∧ I ⊆ f₀ (g₀ I) ∪ g₀ I ∧
          ((f₀ (g₀ I)).card : ℝ) ≤ (1 - δ) * (n : ℝ)) ∧
      (∀ I I' : Finset (Fin n), Audit.A4253s20.IsIndepHyper E I →
        Audit.A4253s20.IsIndepHyper E I' →
        g₀ I ⊆ I' → g₀ I' ⊆ I → g₀ I = g₀ I') := by
  let f₀ : Finset (Fin n) → Finset (Fin n) := fun s => if hs : s ∈ S then f ⟨s, hs⟩ else ∅
  let g₀ : Finset (Fin n) → Finset (Fin n) := fun I =>
    if hI : Audit.A4253.bmsIndependent E I then (g ⟨I, hI⟩).val else ∅
  refine ⟨S, f₀, g₀, hS, fun I hI => ?_, fun I I' hI hI' h1 h2 => ?_⟩
  · have hI' : Audit.A4253.bmsIndependent E I := hI
    have hgI : g₀ I = (g ⟨I, hI'⟩).val := by dsimp only [g₀]; rw [dite_eq_left hI']
    have hgMem : g₀ I ∈ S := hgI ▸ (g ⟨I, hI'⟩).property
    have hfEq : f₀ (g₀ I) = f (g ⟨I, hI'⟩) := by
      dsimp only [f₀]
      rw [dite_eq_left hgMem]
      exact congrArg f (Subtype.ext hgI)
    have hci := hcov ⟨I, hI'⟩
    refine ⟨hgMem, ?_, ?_, ?_⟩
    · rw [hgI]; exact hci.1
    · rw [hfEq, hgI]; exact hci.2.1
    · rw [hfEq]; exact hci.2.2
  · have hI₁ : Audit.A4253.bmsIndependent E I := hI
    have hI₂ : Audit.A4253.bmsIndependent E I' := hI'
    have hg1 : g₀ I = (g ⟨I, hI₁⟩).val := by dsimp only [g₀]; rw [dite_eq_left hI₁]
    have hg2 : g₀ I' = (g ⟨I', hI₂⟩).val := by dsimp only [g₀]; rw [dite_eq_left hI₂]
    rw [hg1] at h1
    rw [hg2] at h2
    rw [hg1, hg2]
    exact congrArg Subtype.val (hcons ⟨I, hI₁⟩ ⟨I', hI₂⟩ h1 h2)

theorem solution : Audit.A4253.claim_20 ↔ Audit.A4253s20.claim_1 := by
  constructor
  · intro h k c hc
    cases k with
    | zero =>
      obtain ⟨δ, hδ, hBody1⟩ := h 1 (by decide) c hc
      refine ⟨δ, hδ, fun n hn E hUnif p hp0 hp1 _ => ?_⟩
      by_cases hE : E = 0
      · subst hE
        have hUnif1 : Audit.A4253.bmsUniform 1 (0 : Audit.A4253.BMSGraph n) := fun e he => by simp at he
        have hCodeg1 : Audit.A4253.bmsCodegreeBound 1 (0 : Audit.A4253.BMSGraph n) c p := by
          intro l _ _
          simp [Audit.A4253.bmsMaximumDegree]
        obtain ⟨S, hS, f, g, hcov, hcons⟩ := hBody1 n hn 0 hUnif1 p hp0 hp1 hCodeg1
        have hS' : ∀ s ∈ S, (s.card : ℝ) ≤ ((0 - 1 : ℕ) : ℝ) * p * (n : ℝ) := by
          intro s hs
          have h1 := hS s hs
          simpa using h1
        exact extend_from_subtypes 0 (((0 - 1 : ℕ) : ℝ) * p * (n : ℝ)) δ S hS' f g hcov hcons
      · obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hE
        have he0 : e = ∅ := Finset.card_eq_zero.mp (hUnif e he)
        have hNoIndep : ∀ I : Finset (Fin n), ¬ Audit.A4253s20.IsIndepHyper E I := by
          intro I hI
          exact hI e he (he0 ▸ Finset.empty_subset I)
        exact ⟨∅, fun _ => ∅, fun _ => ∅, by simp,
          fun I hI => False.elim (hNoIndep I hI),
          fun I _ hI => False.elim (hNoIndep I hI)⟩
    | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      obtain ⟨δ, hδ, hBody⟩ := h (k' + 1) hk c hc
      refine ⟨δ, hδ, fun n hn E hUnif p hp0 hp1 hDeg => ?_⟩
      have hCodeg : Audit.A4253.bmsCodegreeBound (k' + 1) E c p := fun l hl1 hlk => by
        have hB : 0 ≤ c * p ^ (l - 1) * ((E.card : ℝ) / (n : ℝ)) := by positivity
        exact (maxDegree_le_iff E l hB).mpr (hDeg l hl1 hlk)
      obtain ⟨S, hS, f, g, hcov, hcons⟩ := hBody n hn E hUnif p hp0 hp1 hCodeg
      have hS' : ∀ s ∈ S, (s.card : ℝ) ≤ (((k' + 1 - 1 : ℕ) : ℝ)) * p * (n : ℝ) := by
        intro s hs
        have h1 := hS s hs
        have hcast : (((k' + 1 : ℕ) : ℝ) - 1) = ((k' + 1 - 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [← hcast]
        exact h1
      exact extend_from_subtypes E (((k' + 1 - 1 : ℕ) : ℝ) * p * (n : ℝ)) δ S hS' f g hcov hcons
  · intro h k hk c hc
    obtain ⟨δ, hδ, hBody⟩ := h k c hc
    refine ⟨δ, hδ, fun n hn E hUnif p hp0 hp1 hCodeg => ?_⟩
    have hDeg : ∀ l : ℕ, 1 ≤ l → l ≤ k → ∀ T : Finset (Fin n), T.card = l →
        (Audit.A4253s20.multiDeg E T : ℝ) ≤ c * p ^ (l - 1) * ((E.card : ℝ) / (n : ℝ)) := by
      intro l hl1 hlk
      have hB : 0 ≤ c * p ^ (l - 1) * ((E.card : ℝ) / (n : ℝ)) := by positivity
      exact (maxDegree_le_iff E l hB).mp (hCodeg l hl1 hlk)
    obtain ⟨S, f₀, g₀, hS, hcov, hcons⟩ := hBody n hn E hUnif p hp0 hp1 hDeg
    have hS' : ∀ s ∈ S, (s.card : ℝ) ≤ ((k : ℝ) - 1) * p * (n : ℝ) := by
      intro s hs
      have h1 := hS s hs
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
      rw [← hcast]
      exact h1
    refine ⟨S, hS', fun ⟨s, _⟩ => f₀ s, fun ⟨I, hI⟩ => ⟨g₀ I, (hcov I hI).1⟩, ?_, ?_⟩
    · intro ⟨I, hI⟩
      exact ⟨(hcov I hI).2.1, (hcov I hI).2.2.1, (hcov I hI).2.2.2⟩
    · intro ⟨I, hI⟩ ⟨I', hI'⟩ h1 h2
      exact Subtype.ext (hcons I I' hI hI' h1 h2)

end Sub.S6461
