import Mathlib
import Audit.A2765
import Audit.A2765s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2765s10

open SimpleGraph Matrix Audit.A2765 Audit.A2765s10
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

theorem total_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    graph_edge_count G = G.edgeFinset.card := by
  have he (u : V) : (∑ v, if G.Adj u v then 1 else 0 : ℕ) = G.degree u := by
    simpa only [Nat.cast_id] using (G.degree_eq_sum_if_adj (R:=ℕ) u).symm
  unfold graph_edge_count
  simp only [he, G.sum_degrees_eq_twice_card_edges]
  omega

def restricted (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun v h => h.2.2.ne rfl⟩

theorem part_count (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    induced_edge_count G S = inducedEdgeCount G S := by
  have he : induced_edge_count G S = graph_edge_count (restricted G S) := by
    unfold induced_edge_count graph_edge_count
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u ∈ S ∧ v ∈ S ∧ G.Adj u v <;> simp only [restricted, if_pos, if_neg, h]
  rw [he,total_count]
  unfold inducedEdgeCount
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_filter, Sym2.mem_iff]
    change (a ∈ S ∧ b ∈ S ∧ G.Adj a b) ↔ _
    aesop

theorem min_match (hn : 0 < n) (G : SimpleGraph (Fin n)) : mu_n G = adjMinEig hn G := by
  have hx : {x : ℝ | Polynomial.eval x (paper_adjacency_matrix G).charpoly = 0} =
      Set.range (G.isHermitian_adjMatrix ℝ).eigenvalues := by
    have hem : paper_adjacency_matrix G = G.adjMatrix ℝ := by
      ext i j
      simp [paper_adjacency_matrix,adjMatrix_apply]
    rw [hem, ← (G.isHermitian_adjMatrix ℝ).spectrum_real_eq_range_eigenvalues]
    ext x
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.symm
  unfold mu_n
  rw [hx]
  apply IsLeast.csInf_eq
  refine ⟨?_,?_⟩
  · let f := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
    obtain ⟨i,hi⟩ := f.surjective ⟨n-1,by simp; omega⟩
    exact ⟨i,congrArg (G.isHermitian_adjMatrix ℝ).eigenvalues₀ hi⟩
  · rintro _ ⟨i,rfl⟩
    exact herm_min_le_eigenvalues hn _ i

theorem relabel_min (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    @mu_n (Fin n) _ _ (G.comap e.symm) (fun _ _ => Classical.propDecidable _) = mu_n G := by
  have he : @paper_adjacency_matrix (Fin n) (G.comap e.symm) (fun _ _ => Classical.propDecidable _) =
      Matrix.reindex e e (paper_adjacency_matrix G) := by
    ext i j
    simp [paper_adjacency_matrix,comap_adj,reindex_apply]
  unfold mu_n
  rw [he, Matrix.charpoly_reindex]

theorem relabel_card (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) :
    @graph_edge_count (Fin n) _ (G.comap e.symm) (fun _ _ => Classical.propDecidable _) = graph_edge_count G := by
  unfold graph_edge_count
  congr 1
  refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
  refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
  simp [comap_adj]

theorem relabel_part (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (S : Finset V) :
    @induced_edge_count (Fin n) _ _ (G.comap e.symm) (fun _ _ => Classical.propDecidable _) (S.map e.toEmbedding) = induced_edge_count G S := by
  unfold induced_edge_count
  congr 1
  refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
  refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
  have he (a : Fin n) : a ∈ S.map e.toEmbedding ↔ e.symm a ∈ S := by
    simp [Finset.mem_map, ← Equiv.eq_symm_apply]
  simp only [he,comap_adj]

theorem solution : Audit.A2765.claim_10 ↔ Audit.A2765s10.claim_1 := by
  constructor
  · rintro h W fw dw G dc m _ hc rfl A B ha hb hu hd
    let e := Fintype.equivFinOfCardEq hc
    have hm : 0 < m := by
      rw [← hc]
      exact Fintype.card_pos_iff.mpr ⟨ha.choose⟩
    have aux := h m hm (G.comap e.symm) (A.map e.toEmbedding) (B.map e.toEmbedding)
      ha.map hb.map (by rw [Finset.disjoint_iff_inter_eq_empty,← Finset.map_inter, hd,Finset.map_empty])
      (by rw [← Finset.map_union,hu]; exact Finset.map_univ_of_surjective e.surjective)
    rw [← min_match, ← part_count, ← part_count, ← total_count] at aux
    rw [relabel_min G e,relabel_part G e A,relabel_part G e B, relabel_card G e,
        Finset.card_map,Finset.card_map] at aux
    exact aux
  · intro h m hm G A B ha hb hd hu
    have aux := h (Fin m) G m _ (Fintype.card_fin m) rfl A B ha hb hu
      (Finset.disjoint_iff_inter_eq_empty.mp hd)
    rw [min_match hm,part_count,part_count,total_count] at aux
    exact aux

end Sub.S2765s10
