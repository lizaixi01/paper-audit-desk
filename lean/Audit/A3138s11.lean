import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s11

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [UniqueFactorizationMonoid R] [Nontrivial R]
    (d : ℕ) (P : Polynomial R),
    P.natDegree ≤ d → P ≠ 0 →
      Set.ncard {x : R | Polynomial.eval x P = 0} ≤ d

end Audit.A3138s11
