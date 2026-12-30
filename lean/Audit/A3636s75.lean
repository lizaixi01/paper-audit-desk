import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s75

noncomputable def graphOrder {V : Type} (_ : SimpleGraph V) : ℕ :=
  Nat.card V

noncomputable def graphSize {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card { e : Sym2 V // e ∈ G.edgeSet }

noncomputable def numComponents {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

def isForest {V : Type} (G : SimpleGraph V) : Prop :=
  G.IsAcyclic

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (graphSize G : ℤ) - (graphOrder G : ℤ) + (numComponents G : ℤ) = 0 ↔ isForest G

end Audit.A3636s75
