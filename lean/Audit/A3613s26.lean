import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s26

def indepSets {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v)

def indepCount {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (indepSets G).card

noncomputable def edgeFactor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℝ :=
  ((∑ w ∈ e.toMultiset.toFinset, (2 : ℝ) ^ (G.degree w)) - 1) ^ ((1 : ℝ) / (∏ w ∈ e.toMultiset.toFinset, (G.degree w : ℝ)))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≠ 0) →
    (indepCount G : ℝ) ≤ ∏ e ∈ G.edgeFinset, edgeFactor G e

end Audit.A3613s26
