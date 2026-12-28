import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s72

def cycleAdj (m : ℕ) (i j : Fin m) : Bool :=
  decide ((i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)

def torusAdj (m n : ℕ) (x y : Fin m × Fin n) : Bool :=
  (decide (x.2 = y.2) && cycleAdj m x.1 y.1) ||
    (decide (x.1 = y.1) && cycleAdj n x.2 y.2)

def degreeOf {α : Type} [Fintype α] (R : α → α → Bool) (v : α) : ℕ :=
  ((Finset.univ : Finset α).filter (fun w : α => R v w = true)).card

def regularWithDegree {α : Type} [Fintype α] (R : α → α → Bool) (d : ℕ) : Prop :=
  ∀ v : α, degreeOf R v = d

def claim_1 : Prop :=
  ∀ (m n r1 r2 : ℕ),
    3 ≤ m → 3 ≤ n → r1 ≤ m → r2 ≤ n →
      regularWithDegree (torusAdj m n) 4

end Audit.A3636s72
