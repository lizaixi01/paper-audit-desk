import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s36

def isIndependentSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

noncomputable def independentSetCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact ∑ S : Finset V, if isIndependentSet G S then (1 : ℕ) else 0

noncomputable def independentSetPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℝ) : ℝ := by
  classical
  exact ∑ S : Finset V, if isIndependentSet G S then t ^ S.card else 0

def bipartiteDoubleCover {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := x.2 ≠ y.2 ∧ G.Adj x.1 y.1
  symm := by
    constructor
    intro x y h
    exact ⟨fun hxy => h.1 hxy.symm, G.symm.symm x.1 y.1 h.2⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

def claim_1 : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (independentSetCount G) ^ 2 ≤ independentSetCount (bipartiteDoubleCover G)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℝ),
    0 < t →
    (independentSetPoly G t) ^ 2 ≤ (independentSetPoly (bipartiteDoubleCover G) t) ^ 2)

end Audit.A3805s36
