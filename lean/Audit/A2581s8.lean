import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2581s8

abbrev IsPythTriple (n a b c : Nat) : Prop :=
  1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ n ∧ a ^ 2 + b ^ 2 = c ^ 2

def constraints (n : Nat) : Finset (Nat × Nat × Nat) :=
  ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun t => IsPythTriple n t.1 t.2.1 t.2.2)

def occurrence (S : Finset (Nat × Nat × Nat)) (x : Nat) : Nat :=
  (S.filter (fun t => x = t.1 ∨ x = t.2.1 ∨ x = t.2.2)).card

def removeOneOccurrence (S : Finset (Nat × Nat × Nat)) : Finset (Nat × Nat × Nat) :=
  S.filter (fun t =>
    occurrence S t.1 ≠ 1 ∧
    occurrence S t.2.1 ≠ 1 ∧
    occurrence S t.2.2 ≠ 1)

def bceAux : Nat → Finset (Nat × Nat × Nat) → Finset (Nat × Nat × Nat)
  | 0, S => S
  | k + 1, S => bceAux k (removeOneOccurrence S)

def bce (n : Nat) : Finset (Nat × Nat × Nat) :=
  bceAux (constraints n).card (constraints n)

def varsUpTo (n : Nat) (S : Finset (Nat × Nat × Nat)) : Finset Nat :=
  (Finset.range (n + 1)).filter (fun x => 0 < occurrence S x)

def claim_1 : Prop :=
  (varsUpTo 7824 (constraints 7824)).card = 6492 ∧
  (2 * (constraints 7824).card = 18930) ∧
  (varsUpTo 7825 (constraints 7825)).card = 6494 ∧
  (2 * (constraints 7825).card = 18944) ∧
  (varsUpTo 7824 (bce 7824)).card = 3740 ∧
  (2 * (bce 7824).card = 14652) ∧
  (varsUpTo 7825 (bce 7825)).card = 3745 ∧
  (2 * (bce 7825).card = 14672) ∧
  (0 < occurrence (constraints 7824) 2520) ∧
  (∀ i, 1 ≤ i → i ≤ 7824 → i ≠ 2520 →
    occurrence (constraints 7824) i < occurrence (constraints 7824) 2520) ∧
  (0 < occurrence (constraints 7825) 2520) ∧
  (∀ i, 1 ≤ i → i ≤ 7825 → i ≠ 2520 →
    occurrence (constraints 7825) i < occurrence (constraints 7825) 2520)

end Audit.A2581s8
