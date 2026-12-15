import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s33

def HamG {V : Type} [Fintype V] (g : SimpleGraph V) : Prop :=
  ∃ f : ZMod (Fintype.card V) ≃ V, ∀ i, g.Adj (f i) (f (i + 1))

def claim_1 : Prop :=
  ∀ (M : Type) [Fintype M] [DecidableEq M], ∀ s : ℕ, s ≤ Fintype.card M →
    HamG (SimpleGraph.fromRel
      (fun A B : {A : Finset M // A ∈ Finset.univ.powersetCard s} =>
        (symmDiff A.1 B.1).card = 2))

end Audit.A3081s33
