import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs

set_option autoImplicit false

namespace Audit.A1730

def harmonicSum {K : Type} [Field K] : List (Nat × K) → Nat → K
  | [], _ => 1
  | (a, x) :: tail, n =>
    ((List.range n).map (fun j =>
      x^(j + 1) / ((j + 1 : Nat) : K)^a * harmonicSum tail (j + 1))).sum

def validLetters {K : Type} [Field K] (letters : List (Nat × K)) : Prop :=
  ∀ ax ∈ letters, 1 ≤ ax.1 ∧ ax.2 ≠ 0

def rhsPrinted {K : Type} [Field K] (a b : Nat) (x y : K)
    (xs ys : List (Nat × K)) (n : Nat) : K :=
  ((List.range n).map (fun j =>
    let i : Nat := j + 1
    let vi : K := (i : K)
    (a : K)^i / vi^a * harmonicSum xs i * harmonicSum ((b, y) :: ys) i +
    (b : K)^i / vi^b * harmonicSum ((a, x) :: xs) i * harmonicSum ys i -
    ((a * b : Nat) : K)^i / vi^(a + b) * harmonicSum xs i * harmonicSum ys i)).sum

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], ∀ (n a b : Nat) (x y : K)
      (xs ys : List (Nat × K)), 1 ≤ n →
    validLetters ((a, x) :: xs) → validLetters ((b, y) :: ys) →
    harmonicSum ((a, x) :: xs) n * harmonicSum ((b, y) :: ys) n =
      rhsPrinted a b x y xs ys n

end Audit.A1730
