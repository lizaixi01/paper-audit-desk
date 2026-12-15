import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s24

def adjTwoG (x y : Fin 2 × Fin 3 × Fin 2) : Prop :=
  x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.2.2 ≠ y.2.2

def adjThreeK (x y : Fin 3 × Fin 2 × Fin 2) : Prop :=
  x.1 = y.1 ∧ x.2.2 ≠ y.2.2

def isIndependent {V : Type} (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ adj u v

def claim_1 : Prop :=
  ∃ S T : Finset (Fin 2 × Fin 3 × Fin 2),
    S ≠ T ∧
    isIndependent adjTwoG S ∧
    isIndependent adjTwoG T ∧
    (S.filter (fun u => u.2.2 = 0)).card = 3 ∧
    (S.filter (fun u => u.2.2 = 1)).card = 3 ∧
    (T.filter (fun u => u.2.2 = 0)).card = 3 ∧
    (T.filter (fun u => u.2.2 = 1)).card = 3 ∧
    ¬ ∃ U : Finset (Fin 3 × Fin 2 × Fin 2),
      isIndependent adjThreeK U ∧
      (U.filter (fun u => u.2.2 = 0)).card = 3 ∧
      (U.filter (fun u => u.2.2 = 1)).card = 3

end Audit.A3613s24
