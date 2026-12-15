import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s12

def solutionNumber (F : Type) [Field F] [DecidableEq F]
    (D : Finset F) (k : Nat) (b : F) : Nat :=
  ((D.powerset.filter fun s : Finset F => s.card = k ∧ (∑ x ∈ s, x) = b).card)

def claim_1 : Prop :=
  ∀ (p q n k : Nat) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    Fintype.card F = q →
    Nat.Prime p →
    p < q →
    ∀ (D : Finset F),
      D.card = n →
      1 ≤ k →
      k ≤ n →
      n ≤ q - 2 →
      ∀ (b : F),
        |((solutionNumber F D k b : Rat) -
            (1 / (q : Rat)) * (Nat.choose n k : Rat))| ≤
          (((q : Rat) - (p : Rat)) / (q : Rat)) *
            (Nat.choose (k + q - n - 2) (q - n - 2) : Rat) *
            (Nat.choose (q / p - 1) (k / p) : Rat)

end Audit.A3348s12
