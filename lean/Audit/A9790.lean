import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9790

open SimpleGraph Finset
open scoped Classical

def subregular {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ (u : V) (d : ℕ), G.degree u ≠ d ∧ ∀ v, v ≠ u → G.degree v = d

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 4 ≤ Fintype.card V →
    (¬ ∃ d, ∀ v, G.degree v = d) → subregular G →
    ((∃! v, G.degree v = G.maxDegree) ∨ (∃! v, G.degree v = G.minDegree)) ∧
    1 ≤ G.minDegree ∧ (G.edgeFinset.card : ℝ) > (Fintype.card V : ℝ) / 2

abbrev pairGraph : SimpleGraph (Fin 5) :=
  edge 1 2 ⊔ edge 3 4

theorem pair_degrees : ∀ i : Fin 5, pairGraph.degree i = if i = 0 then 0 else 1 := by
  simp_rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,card_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  intro i
  fin_cases i <;> norm_num [pairGraph,edge_adj]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hd : pairGraph.minDegree = 0 := by
    exact Nat.eq_zero_of_le_zero (by simpa [pair_degrees] using pairGraph.minDegree_le_degree 0)
  have hx : pairGraph.maxDegree = 1 := by
    obtain ⟨v,hv⟩ := pairGraph.exists_maximal_degree_vertex
    have hu := pairGraph.degree_le_maxDegree 1
    rw [pair_degrees] at hv hu
    norm_num at hu
    split at hv <;> omega
  have hi : ¬ ∃ d, ∀ v, pairGraph.degree v = d := by
    rintro ⟨d,r⟩
    have hu := (r 0).trans (r 1).symm
    norm_num [pair_degrees] at hu
  have hs : subregular pairGraph := by
    refine ⟨by rw [hx,hd],0,1,?_,?_⟩
    · norm_num [pair_degrees]
    · intro v hv
      simp [pair_degrees,hv]
  have hmin := (h (Fin 5) pairGraph (by simp) hi hs).2.1
  omega

end Audit.A9790
