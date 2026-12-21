import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9039

open scoped BigOperators

noncomputable def LEL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  let h := SimpleGraph.isHermitian_lapMatrix (R := ℝ) G
  ∑ i : Fin (n - 1), Real.sqrt (h.eigenvalues₀ (Fin.castLE (by simp) i))

def IsEmptyGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j : Fin n, ¬ G.Adj i j

def IsSingleEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∀ a b : Fin n, G.Adj a b ↔ (a = i ∧ b = j) ∨ (a = j ∧ b = i)

def IsMatchingGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v : Fin n, G.degree v ≤ 1

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let m : ℝ := (G.edgeFinset.card : ℝ)
    Real.sqrt (2 * m) ≤ LEL G ∧ LEL G ≤ Real.sqrt 2 * m ∧
      (LEL G = Real.sqrt (2 * m) ↔ (IsEmptyGraph G ∨ IsSingleEdge G)) ∧
      (LEL G = Real.sqrt 2 * m ↔ IsMatchingGraph G)

def claim_2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let m : ℝ := (G.edgeFinset.card : ℝ)
    LEL G ≤ Real.sqrt 2 * m ∧ Real.sqrt 2 * m < 2 * m

end Audit.A9039
