import Mathlib.Algebra.Field.Rat

set_option autoImplicit false

namespace Audit.A1783

def originalPairs : List (Nat × Nat) :=
  [(7,2),(7,3),(11,2),(11,3),(13,2),(13,3),(17,2),(17,3)]

def gaussianAt (q n k : Nat) : Nat :=
  let row := (List.range n).foldl (fun previous _ =>
    (List.range (k+1)).map fun j =>
      if j=0 then 1 else previous[j-1]?.getD 0 + q^j*previous[j]?.getD 0) [1]
  row[k]?.getD 0

def qInteger (q k : Nat) : Nat := ((List.range k).map fun j => q^j).sum

def localizedCongruence (input : Nat × Nat) : Prop :=
  let (p,q) := input
  let modulus := qInteger q p ^ 2
  let left := (((List.range (p-1)).map (·+1)).map fun k =>
    (((1 + q^k + q^(2*k)) * gaussianAt q (2*k) k : Nat) : ℚ) /
      (((1+q^k)^2 * qInteger q k * q^(k*(k-1)/2) : Nat) : ℚ)).sum
  let right := ((qInteger q p*(p*p-1)*(q-1)^2 : Nat) : ℚ) / 24
  let difference := left-right
  Nat.gcd difference.den modulus = 1 ∧ difference.num % (modulus : Int) = 0

def claim_1 : Prop := ∀ input ∈ originalPairs, localizedCongruence input

end Audit.A1783
