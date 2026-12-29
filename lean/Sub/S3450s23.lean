import Mathlib
import Audit.A3450
import Audit.A3450s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s23

open SimpleGraph Finset Audit.A3450s23

private theorem triangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    triangleCount G = (G.cliqueFinset 3).card := by
  classical
  unfold triangleCount
  congr 1
  ext U
  rw [mem_filter, mem_cliqueFinset_iff, isNClique_iff]
  simp only [mem_univ, true_and, isTriangleVertexSet]
  exact and_comm

private theorem edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeCount G = G.edgeFinset.card := by
  classical
  symm
  unfold edgeCount
  refine card_bij (fun z _ => z.toFinset) ?_ ?_ ?_
  · intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      have ha : G.Adj x y := mem_edgeFinset.mp hz
      rw [Sym2.toFinset_mk_eq, mem_filter]
      refine ⟨mem_univ _, by simp [ha.ne], ?_⟩
      intro u hu v hv hne
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first | exact ha | exact ha.symm | contradiction
  · intro z _ z' _ he
    exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, he]
  · intro U hu
    obtain ⟨hc, hp⟩ := (mem_filter.mp hu).2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    exact ⟨s(a,b), mem_edgeFinset.mpr (hp a (by simp) b (by simp) hab), Sym2.toFinset_mk_eq⟩

private def mapDec {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) : DecidableRel (G.map e).Adj :=
  fun a b => inferInstance

private theorem mapped {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) [d : DecidableRel (G.map e).Adj] :
    ((G.map e).cliqueFinset 3).card = (G.cliqueFinset 3).card := by
  have hd : d = mapDec G e := Subsingleton.elim _ _
  subst d
  unfold mapDec
  rw [cliqueFinset_map_of_equiv, card_map]

private theorem mappedEdges {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) [d : DecidableRel (G.map e).Adj] :
    (G.map e).edgeFinset.card = G.edgeFinset.card := by
  have hd : d = mapDec G e := Subsingleton.elim _ _
  subst d
  unfold mapDec
  exact card_edgeFinset_map e.toEmbedding G

theorem solution : Audit.A3450.claim_23 ↔ Audit.A3450s23.claim_1 := by
  classical
  constructor
  · intro h a ha
    obtain ⟨c, hc, hh⟩ := h a ha
    refine ⟨c, hc, ?_⟩
    intro n G hg
    rw [triangles] at hg
    obtain ⟨H, inst, hle, hd, hfree⟩ := hh (Fin n) G (by simpa using hg)
    refine ⟨H, fun _ _ h => hle h, ?_, ?_⟩
    · rw [edges, edges]
      rw [card_sdiff_of_subset (edgeFinset_mono hle), Fintype.card_fin] at hd
      exact hd
    · rw [triangles, card_eq_zero, cliqueFinset_eq_empty_iff]
      exact hfree
  · intro h a ha
    obtain ⟨c, hc, hh⟩ := h a ha
    refine ⟨c, hc, ?_⟩
    intro V _ _ G _ hg
    let e := Fintype.equivFin V
    obtain ⟨H, hle', hd, hz⟩ := hh _ (G.map e) (by rw [triangles, mapped]; exact hg)
    letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
    have hle : H.map e.symm ≤ G := by
      have hl : H ≤ G.map e := fun _ _ => hle' _ _
      have hh' := map_monotone e.symm hl
      simpa [SimpleGraph.map_map] using hh'
    letI : DecidableRel (H.map e.symm).Adj := mapDec H e.symm
    refine ⟨H.map e.symm, inferInstance, hle, ?_, ?_⟩
    · rw [card_sdiff_of_subset (edgeFinset_mono hle), mappedEdges H e.symm]
      rw [edges, edges, mappedEdges] at hd
      exact hd
    · rw [← cliqueFinset_eq_empty_iff, ← card_eq_zero, mapped H e.symm]
      rw [triangles] at hz
      exact hz

end Sub.S3450s23
