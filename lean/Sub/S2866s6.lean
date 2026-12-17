import Mathlib
import Audit.A2866
import Audit.A2866s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2866s6

set_option maxHeartbeats 100000 in
private theorem degenerate_agrees {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    Audit.A2866.isDegenerate G d ↔ Audit.A2866s6.IsDegenerate G d := by
  unfold Audit.A2866.isDegenerate Audit.A2866s6.IsDegenerate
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
private theorem exact_degree_agrees {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    Audit.A2866.hasDegeneracy G d ↔ Audit.A2866s6.HasDegeneracy G d := by
  unfold Audit.A2866.hasDegeneracy Audit.A2866s6.HasDegeneracy
  constructor
  · intro h
    refine ⟨(degenerate_agrees G d).1 h.1, ?_⟩
    intro e hsmall
    exact le_of_not_gt (fun hlt => h.2 e hlt ((degenerate_agrees G e).2 hsmall))
  · intro h
    refine ⟨(degenerate_agrees G d).2 h.1, ?_⟩
    intro e hlt hsmall
    exact (not_le_of_gt hlt) (h.2 e ((degenerate_agrees G e).1 hsmall))

set_option maxHeartbeats 100000 in
private theorem clique_agrees {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    Audit.A2866.IsMaxClique G (s : Set (Fin n)) ↔ Audit.A2866s6.IsMaximalClique G s := by
  unfold Audit.A2866.IsMaxClique Audit.A2866s6.IsMaximalClique
  constructor
  · intro h
    exact ⟨h.1, fun _ hcl hsub => Finset.coe_subset.mp (h.2 hcl (Finset.coe_subset.mpr hsub))⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro U hcl hsub
    let u := U.toFinite.toFinset
    have hset : (u : Set (Fin n)) = U := Set.Finite.coe_toFinset _
    rw [← hset] at hcl hsub ⊢
    exact Finset.coe_subset.mpr (h.2 u hcl (Finset.coe_subset.mp hsub))

set_option maxHeartbeats 100000 in
private theorem count_agrees {n : ℕ} (G : SimpleGraph (Fin n)) :
    Audit.A2866.numMaxCliques G = Audit.A2866s6.numMaximalCliques G := by
  unfold Audit.A2866.numMaxCliques Audit.A2866s6.numMaximalCliques
  apply Nat.card_congr
  refine
    { toFun := fun X => ⟨X.val.toFinite.toFinset, ?_⟩
      invFun := fun s => ⟨(s.val : Set (Fin n)), (clique_agrees G s.val).2 s.property⟩
      left_inv := fun X => Subtype.ext (Set.Finite.coe_toFinset _)
      right_inv := fun s => Subtype.ext (Finset.coe_injective (Set.Finite.coe_toFinset _)) }
  apply (clique_agrees G _).1
  rw [Set.Finite.coe_toFinset]
  exact X.property

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2866.claim_6 ↔ Audit.A2866s6.claim_1 := by
  unfold Audit.A2866.claim_6 Audit.A2866s6.claim_1
  constructor
  · intro first d n hd hn
    obtain ⟨upper, G, hG, he⟩ := first n d hd hn
    constructor
    · intro H hH
      rw [← count_agrees H]
      exact upper H ((exact_degree_agrees H d).2 hH)
    · exact ⟨G, (exact_degree_agrees G d).1 hG, (count_agrees G) ▸ he⟩
  · intro second n d hd hn
    obtain ⟨upper, G, hG, he⟩ := second d n hd hn
    constructor
    · intro H hH
      rw [count_agrees H]
      exact upper H ((exact_degree_agrees H d).1 hH)
    · exact ⟨G, (exact_degree_agrees G d).2 hG, (count_agrees G).symm ▸ he⟩

end Sub.S2866s6
