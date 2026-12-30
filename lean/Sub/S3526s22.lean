import Mathlib
import Audit.A3526
import Audit.A3526s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s22

open Finset Audit.A3526 Audit.A3526s22

private lemma uniform_condition {n k : ℕ} {H : Multiset (Finset ℕ)} :
    isKUniformHypergraph n k H ↔ (∀ e ∈ H, e ∈ kSubsets n k) := by
  simp only [isKUniformHypergraph, kSubsets, mem_powersetCard]

private lemma counting (H : Multiset (Finset ℕ)) (P : Finset ℕ → Prop) [DecidablePred P] :
    (∑ e ∈ H.toFinset, if P e then Multiset.count e H else 0) = (H.filter P).card := by
  have sub : ∀ e ∈ H.filter P, e ∈ H.toFinset :=
    fun e he => Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp he).1
  rw [← Multiset.sum_count_eq_card sub]
  simp only [Multiset.count_filter]

private lemma degree_eq (H : Multiset (Finset ℕ)) : vertexDeg H = multiDeg H := by
  funext v
  exact counting H (fun e => v ∈ e)

private lemma max_eq (n : ℕ) (H : Multiset (Finset ℕ)) : maxDeg n H = multiMaxDeg n H := by
  unfold maxDeg multiMaxDeg
  rw [degree_eq]

private lemma average_eq (n : ℕ) (H : Multiset (Finset ℕ)) : avgDeg n H = multiAvgDeg n H := by
  unfold avgDeg multiAvgDeg
  rw [degree_eq, Nat.cast_sum]

private lemma codegree_eq (H : Multiset (Finset ℕ)) (v w : ℕ) :
    codeg H v w = multiCodeg H v w :=
  counting H (fun e => v ∈ e ∧ w ∈ e)

private lemma zero_uniform {n : ℕ} {H : Multiset (Finset ℕ)}
    (hu : isKUniformHypergraph n 0 H) : multiMaxDeg n H = 0 := by
  have van (v : ℕ) : multiDeg H v = 0 := by
    unfold multiDeg
    rw [Multiset.card_eq_zero]
    apply Multiset.eq_zero_of_forall_notMem
    intro e he
    have m := Multiset.mem_filter.mp he
    exact (notMem_empty v) ((card_eq_zero.mp (hu e m.1).2) ▸ m.2)
  simp [multiMaxDeg,van]

theorem solution : Audit.A3526.claim_22 ↔ Audit.A3526s22.claim_1 := by
  unfold Audit.A3526s22.claim_1
  simp only [average_eq, max_eq, codegree_eq, sup_eq_biUnion]
  constructor
  · intro h k δ hδ
    by_cases hz : k = 0
    · subst k
      refine ⟨1,1,by norm_num,?_⟩
      intro n _ H hu c eq hc _
      rw [zero_uniform hu, Nat.cast_zero, div_zero] at eq
      exact (hc.ne eq).elim
    obtain ⟨N,ε,he,claim⟩ := h k δ (Nat.pos_of_ne_zero hz) hδ
    refine ⟨max N 1,ε,he,?_⟩
    intro n hn H hu c eq hc small
    obtain ⟨M,hm,dis,bd⟩ := claim n H c ((le_max_left _ _).trans hn)
      ((le_max_right _ _).trans hn) (uniform_condition.mp hu) hc eq small
    exact ⟨M,⟨hm,dis⟩,bd⟩
  · intro h k δ _ hδ
    obtain ⟨N,ε,he,claim⟩ := h k δ hδ
    refine ⟨N,ε,he,?_⟩
    intro n H c hn _ hi hc eq small
    obtain ⟨M,⟨hm,dis⟩,bd⟩ := claim n hn H (uniform_condition.mpr hi) c eq hc small
    exact ⟨M,hm,dis,bd⟩

end Sub.S3526s22
