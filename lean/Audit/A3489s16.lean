import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s16

def chainRange (lower upper : Int) : Set Int :=
  {u | ∃ j : Nat, u = lower + 4 * (j : Int) ∧ lower ≤ u ∧ u ≤ upper}

def claim_1 : Prop :=
  ∀ n : Nat,
    ∀ a b : Int, a = 1 ∨ a = -1 → b = 1 ∨ b = -1 →
      ((a = b ∧ Even n ∧ -(n : Int) ∈ chainRange (-(n : Int)) (n : Int)) ∨
       (a = b ∧ Odd n ∧ -((n : Int) - 2) ∈ chainRange (-((n : Int) - 2)) (n : Int)) ∨
       (a ≠ b ∧ Even n ∧ -((n : Int) - 2) ∈ chainRange (-((n : Int) - 2)) ((n : Int) - 2)) ∨
       (a ≠ b ∧ Odd n ∧ -(n : Int) ∈ chainRange (-(n : Int)) ((n : Int) - 2)))

end Audit.A3489s16
