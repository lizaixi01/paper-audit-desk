import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s8

def beginsWithTwo (w : List (Fin 3)) : Prop :=
  ∃ v : List (Fin 3), w = (2 : Fin 3) :: v

def endsWithTwo (w : List (Fin 3)) : Prop :=
  ∃ v : List (Fin 3), w = v ++ [(2 : Fin 3)]

def sequentialPeriodWellDefined (w : List (Fin 3)) : Prop :=
  ∃ p : ℝ, True

def claim_1 : Prop :=
  ∀ w : List (Fin 3), w ≠ [] →
    (sequentialPeriodWellDefined w ↔ (beginsWithTwo w ∧ endsWithTwo w))

end Audit.A3410s8
