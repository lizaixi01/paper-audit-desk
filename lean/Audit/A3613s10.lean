import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s10

noncomputable def indPoly {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI : DecidablePred (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) := Classical.decPred _
  ∑ I ∈ Finset.univ.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v), lam ^ I.card

def isBipartiteGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 2, ∀ u v : V, G.Adj u v → c u ≠ c v

def isRegularGraph {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard = d

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (N d : ℕ) (lam : ℝ),
    Fintype.card V = N →
    isRegularGraph G d →
    isBipartiteGraph G →
    0 ≤ lam →
    indPoly G lam ≤ (2 * (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s10
