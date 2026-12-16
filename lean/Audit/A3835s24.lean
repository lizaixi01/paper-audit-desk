import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s24

noncomputable def spectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ (G.adjMatrix ℝ).mulVec v = x • v}

def IsIrregularGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ¬ ∃ d : ℕ, ∀ v : V, G.degree v = d

def IsSubregularGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ d : ℕ, ∃ u : V, (∀ v : V, v ≠ u → G.degree v = d) ∧ G.degree u ≠ d

def claim_1 : Prop :=
  ∀ (n m : ℕ), 4 ≤ n →
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.edgeFinset.card = m →
      IsIrregularGraph G → ¬ IsSubregularGraph G →
      spectralRadius G - 2 * (m : ℝ) / (n : ℝ) > 1 / (2 * (m : ℝ) + 2 * (n : ℝ))

end Audit.A3835s24
