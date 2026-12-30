import Audit.A8982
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
namespace Sub.S11100

open Audit.A8982 Finset
open scoped BigOperators

private def witness : SimpleGraph (Fin 10) where
  Adj i j := i ≠ j ∧ i ≠ 0 ∧ j ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem edgeCount : Nat.card witness.edgeSet = 36 := by
  let _ : DecidableRel witness.Adj :=
    fun i j => inferInstanceAs (Decidable (i ≠ j ∧ i ≠ 0 ∧ j ≠ 0))
  have h := witness.sum_degrees_eq_twice_card_edges
  have h1 : (∑ i, witness.degree i) = 72 := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
    decide
  rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet]
  omega

private theorem pathNeighbor (a : forestVertex [5,5]) :
    ∃ b, (forestG [5,5]).Adj a b := by
  obtain ⟨i,j⟩ := a
  have hi : 2 ≤ [5,5].get i := by fin_cases i <;> decide
  by_cases h : j.val = 0
  · let k : Fin ([5,5].get i) := ⟨1, by omega⟩
    refine ⟨⟨i,k⟩,?_,Or.inl ⟨rfl,?_⟩⟩
    · intro he
      have ht := congrArg (fun u : forestVertex [5,5] => u.2.val) he
      exact Nat.zero_ne_one (h.symm.trans ht)
    · change j.val + 1 = 1
      omega
  · let k : Fin ([5,5].get i) := ⟨j.val-1,by omega⟩
    refine ⟨⟨i,k⟩,?_,Or.inr ⟨rfl,?_⟩⟩
    · intro he
      have ht := congrArg (fun u : forestVertex [5,5] => u.2.val) he
      change j.val = j.val-1 at ht
      omega
    · change j.val-1+1 = j.val
      omega


private theorem noTwoPaths : ¬ HasSubgraph witness (forestG [5,5]) := by
  rintro ⟨f,hf,h⟩
  let _ : Fintype (forestVertex [5,5]) := by unfold forestVertex; infer_instance
  have hc : Fintype.card (forestVertex [5,5]) = Fintype.card (Fin 10) := by
    rw [Fintype.card_fin]
    change Fintype.card (Σ i : Fin ([5,5].length), Fin ([5,5].get i)) = 10
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    decide
  obtain ⟨a,ha⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩).2 0
  obtain ⟨b,hb⟩ := pathNeighbor a
  exact (h a b hb).2.1 ha

private theorem upperByEx {γ : Type} (G : SimpleGraph γ)
    (hc : Nat.card γ = 10) (h : ¬ HasSubgraph G (forestG [5,5])) :
    Nat.card G.edgeSet ≤ exN 10 (forestG [5,5]) := by
  classical
  let _ : Finite γ := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite γ
  have eq : Fintype.card γ = 10 := by simpa [Nat.card_eq_fintype_card] using hc
  let e := (Fintype.equivFinOfCardEq eq).symm
  let X := SimpleGraph.comap e G
  have hx : ¬ HasSubgraph X (forestG [5,5]) := by
    rintro ⟨f,hf,hf'⟩
    exact h ⟨e ∘ f,e.injective.comp hf,hf'⟩
  have bound : Nat.card G.edgeSet ≤ Nat.choose 10 2 := by
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet,← eq]
    exact SimpleGraph.card_edgeFinset_le_card_choose_two
  unfold exN
  exact Nat.le_findGreatest bound ⟨X,hx,Nat.card_congr (SimpleGraph.Iso.comap e G).mapEdgeSet⟩


private theorem joined_no_isolate {α β : Type} [Nonempty α] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) (z : α ⊕ β) :
    ∃ w, (joinG G H).Adj z w := by
  cases z with
  | inl i =>
    obtain ⟨j⟩ := (inferInstance : Nonempty β)
    exact ⟨Sum.inr j,by simp [joinG]⟩
  | inr i =>
    obtain ⟨j⟩ := (inferInstance : Nonempty α)
    exact ⟨Sum.inl j,by simp [joinG]⟩

theorem solution : ¬ Audit.A8982.claim_1 := by
  intro h
  obtain ⟨hc,hclass⟩ := h 10 le_rfl
  have hbound : exN 10 (forestG [5,5]) = 36 :=
    hc.trans (by decide)
  have ext : IsExtremalFor witness (forestG [5,5]) := by
    refine ⟨noTwoPaths,?_⟩
    intro γ G hsize hG
    rw [edgeCount,← hbound]
    exact upperByEx G (by simpa using hsize) hG
  rcases hclass (Fin 10) witness (by simp) ext with
    ⟨β,G,hsize,_,e,_⟩ | ⟨e,he⟩
  · let _ : Finite β := Nat.finite_of_card_ne_zero (by omega)
    have hsum := Nat.card_congr e
    rw [Nat.card_sum,hsize,Nat.card_fin,Nat.card_fin] at hsum
    omega
  · obtain ⟨w,hw⟩ := joined_no_isolate (completeG 3)
      (unionG (completeG 2) (emptyG (10-5))) (e 0)
    obtain ⟨j,rfl⟩ := e.surjective w
    exact ((he 0 j).mpr hw).2.1 rfl

end Sub.S11100
