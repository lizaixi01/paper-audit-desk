import Mathlib
import Audit.A2686
import Audit.A2686s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2686s6

open Audit.A2686 Audit.A2686s6

theorem ec_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    InducedEdgeCount G S = ecount G S := by
  classical
  let D := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  let ltP := fun p : Fin n × Fin n => p.1 < p.2
  have hsum : InducedEdgeCount G S = D.card / 2 := by
    unfold InducedEdgeCount D
    simp only [Finset.card_filter, Finset.sum_product]
  have hpos : ecount G S = (D.filter ltP).card := by
    unfold ecount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, D, ltP, Finset.mem_univ, true_and]
    tauto
  have hsym : (D.filter ltP).card = (D.filter (fun p => ¬ltP p)).card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [D,ltP,Finset.mem_filter,Finset.mem_product, Prod.swap_prod_mk] at h ⊢
      exact ⟨⟨⟨h.1.1.2,h.1.1.1⟩,h.1.2.symm⟩,not_lt_of_ge h.2.le⟩
    · intro p _ q _ h
      exact Prod.swap_injective h
    · rintro ⟨x,y⟩ h
      refine ⟨(y,x),?_,rfl⟩
      simp only [D,ltP,Finset.mem_filter,Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.1.2,h.1.1.1⟩,h.1.2.symm⟩,
        lt_of_le_of_ne (le_of_not_gt h.2) (Ne.symm h.1.2.ne)⟩
  have hs := Finset.card_filter_add_card_filter_not (s := D) ltP
  rw [hsum,hpos]
  omega

theorem zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    InducedEdgeCount G S = 0 ↔ G.IsIndepSet (S : Set (Fin n)) := by
  classical
  rw [ec_eq, G.isIndepSet_iff]
  unfold ecount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_zero]
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x hx y hy hne ha
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact h (x,y) ⟨hl,hx,hy,ha⟩
    · exact h (y,x) ⟨hl,hy,hx,ha.symm⟩
  · intro h p hp
    exact h hp.2.1 hp.2.2.1 hp.1.ne hp.2.2.2

theorem is_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    IndependentSetCount G t =
      Nat.card {S : Finset (Fin n) // S.card = t ∧ G.IsIndepSet (S : Set (Fin n))} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
    Finset.subset_univ, true_and, zero_iff]

theorem ec_transfer {V : Type} [DecidableEq V] {n : ℕ}
    (e : V ≃ Fin n) (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    InducedEdgeCount (G.comap e.symm) (S.map e.toEmbedding) = InducedEdgeCount G S := by
  unfold InducedEdgeCount
  simp only [Finset.sum_map, Finset.filter_map, Finset.card_map, Function.comp_def,
    Equiv.coe_toEmbedding, SimpleGraph.comap_adj, e.symm_apply_apply]

theorem transfer {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}
    (e : V ≃ Fin n) (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    IndependentSetCount G t = IndependentSetCount (G.comap e.symm) t := by
  unfold IndependentSetCount
  refine Finset.card_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_
  · intro S h
    simpa only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.card_map, ec_transfer] using h
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro T ht
    let S := T.map e.symm.toEmbedding
    have hs : S.map e.toEmbedding = T := by
      ext i
      simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
    refine ⟨S,?_,hs⟩
    rw [← hs] at ht
    simpa only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        Finset.card_map, ec_transfer] using ht

theorem solution : Audit.A2686.claim_6 ↔ Audit.A2686s6.claim_1 := by
  classical
  constructor
  · intro h n r R t V f d G a α hn hα hα' hm hsup hrt
    let e := (Fintype.equivFin V).trans (finCongr hn)
    rw [transfer e G, is_count]
    apply h n (G.comap e.symm) r R t α hα hα' hm _ hrt
    intro T ht
    let S := T.map e.symm.toEmbedding
    have hs : S.map e.toEmbedding = T := by
      ext i
      simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
    rw [← hs, Finset.card_map, ← ec_eq, ec_transfer]
    apply hsup S
    simpa only [S, Finset.card_map] using ht
  · intro h n G r R t α hα hα' hm hsup hrt
    rw [← is_count]
    apply h n r R t (Fin n) G α (Fintype.card_fin _) hα hα' hm _ hrt
    intro S hs
    rw [ec_eq]
    exact hsup S hs

end Sub.S2686s6
