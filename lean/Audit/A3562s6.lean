import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s6

def sumSet {G : Type} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : Finset G :=
  A.image₂ (· + ·) B

def negSet {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  A.image (fun a => -a)

-- For a positive integer l, lA := (l-1)A + A is the set of l-fold sums in A
-- (allowing repetition); the value at 0 is the auxiliary base case {0}, so
-- that 1A = A, 2A = A + A, 3A = 2A + A, 4A = 3A + A, and in general the
-- index l counts the number of copies of A being summed.
def iteratedSum {G : Type} [AddCommGroup G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => ({0} : Finset G)
  | l + 1, A => sumSet (iteratedSum l A) A

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
    negSet A = A →
    ∀ C : ℕ, 1 ≤ C →
      (iteratedSum 4 A).card ≤ C * A.card →
      ∀ k : ℕ, 4 ≤ k →
        (iteratedSum k A).card ≤ Nat.choose (C + k - 3) (k - 2) * C * A.card

end Audit.A3562s6
