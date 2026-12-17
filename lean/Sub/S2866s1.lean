import Mathlib
import Audit.A2866
import Audit.A2866s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2866s1

set_option maxHeartbeats 100000 in
private theorem degenerate_agrees {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    Audit.A2866.isDegenerate G d ↔
      (∀ s : Finset (Fin n), s.Nonempty → ∃ v ∈ s, (G.neighborSet v ∩ (s : Set (Fin n))).ncard ≤ d) := by
  unfold Audit.A2866.isDegenerate
  constructor
  · intro h s hs
    let K := (⊤ : G.Subgraph).induce (s : Set (Fin n))
    have hs' : K.verts.Nonempty := hs
    obtain ⟨v, hv, hdegree⟩ := h K hs'
    have neighbors : K.neighborSet v = G.neighborSet v ∩ (s : Set (Fin n)) := by
      apply Set.ext
      intro u
      change (v ∈ K.verts ∧ u ∈ K.verts ∧ (⊤ : G.Subgraph).Adj v u) ↔
        G.Adj v u ∧ u ∈ K.verts
      rw [SimpleGraph.Subgraph.top_adj]
      constructor
      · exact fun hu => ⟨hu.2.2, hu.2.1⟩
      · exact fun hu => ⟨hv, hu.2, hu.1⟩
    rw [neighbors] at hdegree
    exact ⟨v, hv, hdegree⟩
  · intro h K hs
    let s := K.verts.toFinite.toFinset
    have hset : (s : Set (Fin n)) = K.verts := Set.Finite.coe_toFinset _
    have hs' : s.Nonempty := by
      obtain ⟨v, hv⟩ := hs
      refine ⟨v, ?_⟩
      change v ∈ (s : Set (Fin n))
      rw [hset]
      exact hv
    obtain ⟨v, hv, hdegree⟩ := h s hs'
    change v ∈ (s : Set (Fin n)) at hv
    rw [hset] at hv hdegree
    have hsub : K.neighborSet v ⊆ G.neighborSet v ∩ K.verts :=
      fun _ hu => ⟨K.neighborSet_subset v hu, K.neighborSet_subset_verts v hu⟩
    exact ⟨v, hv, (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hdegree⟩

set_option maxHeartbeats 100000 in
private theorem bound_agrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    Audit.A2866.isDegenerate G d ↔ Audit.A2866s1.SubgraphDegreeBound G d := by
  have card_agrees (v : Fin n) (s : Finset (Fin n)) :
      (G.neighborSet v ∩ (s : Set (Fin n))).ncard = (G.neighborFinset v ∩ s).card := by
    have sets : ((G.neighborFinset v ∩ s : Finset (Fin n)) : Set (Fin n)) =
        G.neighborSet v ∩ (s : Set (Fin n)) :=
      (Finset.coe_inter _ _).trans (congrArg (fun t : Set (Fin n) => t ∩ (s : Set (Fin n)))
        (SimpleGraph.coe_neighborFinset G v))
    exact (congrArg Set.ncard sets.symm).trans (Set.ncard_coe_finset _)
  unfold Audit.A2866s1.SubgraphDegreeBound
  constructor
  · intro h s hs
    obtain ⟨v, hv, hb⟩ := (degenerate_agrees G d).1 h s hs
    exact ⟨v, hv, card_agrees v s ▸ hb⟩
  · intro h
    apply (degenerate_agrees G d).2
    intro s hs
    obtain ⟨v, hv, hb⟩ := h s hs
    exact ⟨v, hv, (card_agrees v s).symm ▸ hb⟩

set_option maxHeartbeats 100000 in
private theorem degree_agrees {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    Audit.A2866.hasDegeneracy G d ↔ Audit.A2866s1.HasDegeneracy G d := by
  unfold Audit.A2866.hasDegeneracy Audit.A2866s1.HasDegeneracy
  constructor
  · intro h
    exact ⟨(bound_agrees G d).1 h.1, fun e he hb => h.2 e he ((bound_agrees G e).2 hb)⟩
  · intro h
    exact ⟨(bound_agrees G d).2 h.1, fun e he hb => h.2 e he ((bound_agrees G e).1 hb)⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2866.claim_1 ↔ Audit.A2866s1.claim_1 := by
  unfold Audit.A2866.claim_1 Audit.A2866s1.claim_1
  constructor
  · intro first n G _ d h
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact first n d G ((degree_agrees G d).2 h)
  · intro second n d G h
    classical
    have hb := second n G d ((degree_agrees G d).1 h)
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact hb

end Sub.S2866s1
