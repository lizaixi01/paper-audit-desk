import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s36

open Classical

noncomputable def muVal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup (spectrum ℝ (SimpleGraph.adjMatrix ℝ G))

def isIrregularGraph {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ¬ ∃ d : ℕ, ∀ v : V, G.degree v = d

def isSubregularGraph {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ u : V, ∀ v w : V, v ≠ u → w ≠ u → G.degree v = G.degree w

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m Δ : ℕ),
    Fintype.card V = n →
    4 ≤ n →
    G.edgeFinset.card = m →
    isIrregularGraph G →
    isSubregularGraph G →
    Δ = G.maxDegree →
    muVal G - 2 * (m : ℝ) / (n : ℝ) > 1 / ((n : ℝ) * (Δ : ℝ) + 2 * (n : ℝ))

end Audit.A3835s36
