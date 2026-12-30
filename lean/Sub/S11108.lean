import Audit.A9000
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11108

open Audit.A9000

private theorem noForest : ¬ HasSubgraph (completeG 14) (forestG [6,6,4]) := by
  rintro ⟨f,hf,_⟩
  let _ : Fintype (forestVertex [6,6,4]) := by unfold forestVertex; infer_instance
  have hi := Fintype.card_le_of_injective f hf
  have hc : Fintype.card (forestVertex [6,6,4]) = 16 := by
    change Fintype.card (Σ i : Fin ([6,6,4].length), Fin ([6,6,4].get i)) = 16
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide
  rw [hc,Fintype.card_fin] at hi
  omega

private theorem extremal : IsExtremalFor (completeG 14) (forestG [6,6,4]) := by
  classical
  refine ⟨noForest,?_⟩
  intro γ G hsize _
  have hc : Nat.card γ = 14 := hsize.trans (Nat.card_fin _)
  let _ : Finite γ := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite γ
  have eq : Fintype.card γ = 14 := by simpa [Nat.card_eq_fintype_card] using hc
  let e := (Fintype.equivFinOfCardEq eq).symm
  let H := SimpleGraph.comap e G
  have he : Nat.card H.edgeSet = Nat.card G.edgeSet :=
    Nat.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet
  rw [← he]
  exact Nat.card_le_card_of_injective
    (Set.inclusion (show H.edgeSet ⊆ (completeG 14).edgeSet from
      SimpleGraph.edgeSet_mono le_top)) (Set.inclusion_injective _)


theorem solution : ¬ Audit.A9000.claim_1 := by
  intro h
  rcases h.2 14 1 le_rfl (Fin 14) (completeG 14) (Nat.card_fin _) extremal with
    ⟨β,G,hsize,_,_⟩ | ⟨e,he⟩
  · omega
  · let x : Fin (8*1-1) ⊕ Fin (14-8*1+1) := Sum.inr 0
    let y : Fin (8*1-1) ⊕ Fin (14-8*1+1) := Sum.inr 1
    have hxy : x ≠ y := by decide
    have hAdj : (completeG 14).Adj (e.symm x) (e.symm y) :=
      (SimpleGraph.top_adj _ _).mpr (e.symm.injective.ne hxy)
    have hbad := (he _ _).mp hAdj
    rw [e.apply_symm_apply,e.apply_symm_apply] at hbad
    simp [x,y,joinG,emptyG] at hbad

end Sub.S11108
