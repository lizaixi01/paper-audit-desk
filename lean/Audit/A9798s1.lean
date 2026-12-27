import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9798s1

def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] [Nontrivial L] (q : L),
    (∀ S : Set L, q = sSup S → q ∈ S) →
    ∀ x y : L, q = x ⊔ y → q = x ∨ q = y

end Audit.A9798s1
