import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s40

def endpointComparable {L : Type} [PartialOrder L] (x y : L) : Prop :=
  x ≤ y ∨ y ≤ x

def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] (n : ℕ) (a b : Fin (n + 1) → L),
    (∀ i, a i ≤ b i) →
    a 0 = ⊥ →
    b (Fin.last n) = ⊤ →
    (∀ i : Fin n, b i.castSucc = a i.succ) →
    ∀ x i, endpointComparable x (a i) ∧ endpointComparable x (b i)

end Audit.A4765s40
