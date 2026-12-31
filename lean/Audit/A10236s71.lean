import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s71

def rowInTable (p n : Nat) : Prop :=
  (p = 100 ∧ n = 20) ∨
  (p = 100 ∧ n = 50) ∨
  (p = 1000 ∧ n = 20) ∨
  (p = 1000 ∧ n = 50) ∨
  (p = 1000 ∧ n = 70)

def inExampleOne (p n k : Nat) : Prop :=
  k < 4 ∧ rowInTable p n

def rhoValue : Nat → Rat
  | 0 => 0
  | 1 => 1 / 10
  | 2 => 1 / 2
  | 3 => 9 / 10
  | _ => 0

def chooseRho (k : Nat) (a b c d : Rat) : Rat :=
  if k = 0 then a
  else if k = 1 then b
  else if k = 2 then c
  else d

def sisAcc : Nat → Nat → Nat → Rat
  | 100, 20, k => chooseRho k (755 / 1000) (855 / 1000) (690 / 1000) (670 / 1000)
  | 100, 50, k => chooseRho k 1 1 1 1
  | 1000, 20, k => chooseRho k (205 / 1000) (255 / 1000) (145 / 1000) (85 / 1000)
  | 1000, 50, k => chooseRho k (990 / 1000) (960 / 1000) (870 / 1000) (860 / 1000)
  | 1000, 70, k => chooseRho k 1 (995 / 1000) (970 / 1000) (970 / 1000)
  | _, _, _ => 0

def lassoAcc : Nat → Nat → Nat → Rat
  | 100, 20, k => chooseRho k (970 / 1000) (990 / 1000) (985 / 1000) (870 / 1000)
  | 100, 50, k => chooseRho k 1 1 1 1
  | 1000, 20, k => chooseRho k (340 / 1000) (555 / 1000) (556 / 1000) (220 / 1000)
  | 1000, 50, k => chooseRho k 1 1 1 1
  | 1000, 70, k => chooseRho k 1 1 1 1
  | _, _, _ => 0

def isisAcc : Nat → Nat → Nat → Rat
  | 100, 20, k => chooseRho k 1 1 1 1
  | 100, 50, k => chooseRho k 1 1 1 1
  | 1000, 20, k => chooseRho k 1 1 1 1
  | 1000, 50, k => chooseRho k 1 1 1 1
  | 1000, 70, k => chooseRho k 1 1 1 1
  | _, _, _ => 0

def selectedSize (m p n k : Nat) : Nat :=
  n - 1

def claim_1 : Prop :=
  (∀ p n k, inExampleOne p n k → isisAcc p n k = (1 : Rat)) ∧
  (∀ p n k, inExampleOne p n k → sisAcc p n k ≤ lassoAcc p n k) ∧
  (∀ p n k, inExampleOne p n k → lassoAcc p n k ≤ isisAcc p n k) ∧
  (∀ p n k, inExampleOne p n k → sisAcc p n k ≤ isisAcc p n k) ∧
  (∀ n k, (n = 20 ∨ n = 50) → k < 4 →
    sisAcc 1000 n k ≤ sisAcc 100 n k ∧
    lassoAcc 1000 n k ≤ lassoAcc 100 n k) ∧
  (∀ p n, rowInTable p n →
    sisAcc p n 3 ≤ sisAcc p n 0 ∧
    lassoAcc p n 3 ≤ lassoAcc p n 0) ∧
  (∀ m p n k, m < 3 → inExampleOne p n k →
    selectedSize m p n k = n - 1)

end Audit.A10236s71
