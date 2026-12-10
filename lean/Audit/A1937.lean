import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1937

def secondCoordinate (n : Nat) : Nat :=
  if n % 2 = 0 then 2^n else 3^n

def pairGcd (n : Nat) : Nat := Nat.gcd (2^n-1) (secondCoordinate n-1)

def claim_1 : Prop :=
  ∀ (n : Nat) (e : ℝ), 2 ≤ n → n % 2 = 0 → e ≤ 1/2 →
    ¬ Real.log (pairGcd n) < e*((n:ℝ)*Real.log 2)

def firstRecurrence (a m : Nat) : Nat := m*a^m
def secondRecurrence (a n : Nat) : Nat := a^n
def leftIndex (a i : Nat) : Nat := a^i
def rightIndex (a i : Nat) : Nat := a^i+i

def claim_2 : Prop :=
  ∀ (a i : Nat), 0 < a → 0 < i →
    firstRecurrence a (leftIndex a i) = secondRecurrence a (rightIndex a i)

def negligibleGap (a : Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ i : Nat, N ≤ i →
    k*(rightIndex a i - leftIndex a i) < max (leftIndex a i) (rightIndex a i)

def claim_3 : Prop := ∀ a : Nat, 0 < a → negligibleGap a

end Audit.A1937
