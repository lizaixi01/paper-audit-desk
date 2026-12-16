import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s16

def chainValue (n : Nat) (sa sb : Int) (spins : List Int) : Int :=
  let full := sa :: spins ++ [sb]
  ((full.zip full.tail).map (fun p => p.1 * p.2)).sum

def chainValueSet (n : Nat) (sa sb : Int) : Set Int :=
  {u | ∃ spins : List Int,
    spins.length = n - 1 ∧
    (∀ x ∈ spins, x = 1 ∨ x = -1) ∧
    u = chainValue n sa sb spins}

def arithmeticRange (lo hi u : Int) : Prop :=
  ∃ q : Int, u = lo + 4 * q ∧ lo ≤ u ∧ u ≤ hi

def claim_1 : Prop :=
  ∀ (n : Nat) (sa sb : Int),
    0 < n →
    (sa = 1 ∨ sa = -1) →
    (sb = 1 ∨ sb = -1) →
    ((sa = sb ∧ Even n →
      ∀ u : Int, u ∈ chainValueSet n sa sb ↔
        arithmeticRange (-(n : Int)) (n : Int) u) ∧
    (sa = sb ∧ Odd n →
      ∀ u : Int, u ∈ chainValueSet n sa sb ↔
        arithmeticRange (-((n : Int) - 2)) (n : Int) u) ∧
    (sa ≠ sb ∧ Even n →
      ∀ u : Int, u ∈ chainValueSet n sa sb ↔
        arithmeticRange (-((n : Int) - 2)) ((n : Int) - 2) u) ∧
    (sa ≠ sb ∧ Odd n →
      ∀ u : Int, u ∈ chainValueSet n sa sb ↔
        arithmeticRange (-(n : Int)) ((n : Int) - 2) u))

end Audit.A3489s16
