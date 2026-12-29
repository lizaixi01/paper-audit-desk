import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10811s1

def claim_1 : Prop :=
  forall (Omega : Type) (N : Nat) (Pr : Set Omega -> Real)
    (risk : Fin N -> Real) (alpha delta : Real)
    (p : Omega -> Fin N -> Real)
    (A : (Fin N -> Real) -> Set (Fin N)),
    0 <= delta -> delta <= 1 ->
    (forall j, alpha < risk j -> forall u : Real, 0 <= u -> u <= 1 ->
      Pr {omega | p omega j <= u} <= u) ->
    (forall q : Omega -> Fin N -> Real,
      (forall j, alpha < risk j -> forall u : Real, 0 <= u -> u <= 1 ->
        Pr {omega | q omega j <= u} <= u) ->
      Pr {omega | A (q omega) ⊆ {j | risk j <= alpha}} >= 1 - delta) ->
    Pr {omega | forall j, j ∈ A (p omega) -> risk j <= alpha} >= 1 - delta

end Audit.A10811s1
