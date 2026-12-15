import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s86

def zerosCount {F : Type} [Field F] [DecidableEq F] (D : Finset F) (p : Polynomial F) : Nat :=
  (D.filter fun x => p.eval x = 0).card

def IsDeepHole {F : Type} [Field F] [DecidableEq F] [Fintype F] (D : Finset F) (k : Nat) (u : Polynomial F) : Prop :=
  (∀ v : Polynomial F, v.natDegree < k → D.card - k ≤ D.card - zerosCount D (u - v)) ∧
  (∃ v : Polynomial F, v.natDegree < k ∧ D.card - zerosCount D (u - v) = D.card - k)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (D : Finset F) (k : Nat) (u : Polynomial F),
    Fintype.card F ≥ D.card →
    D.card ≥ Fintype.card F - 1 →
    Fintype.card F > 5 →
    1 ≤ k →
    k ≤ D.card →
    2 < k →
    (k : Int) < (Fintype.card F : Int) - 3 →
    u.natDegree = k + 1 →
    (¬ IsDeepHole D k u) ∧
    ((¬ IsDeepHole D k u) ↔
      ∀ b : F, ∃ x : Fin (k + 1) → F,
        (∀ i, x i ∈ D) ∧ Function.Injective x ∧ ∑ i, x i = b)

end Audit.A3269s86
