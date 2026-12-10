import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1809

def oldPrimes : List Nat := [3,5,7,11,13,17]

def clearedBinomialSum (p d : Nat) : Nat :=
  ((List.range p).map fun k =>
    (Nat.choose (2*k) k)^2 * Nat.choose (2*k) (k+d) * 64^(p-1-k)).sum

def compositionCoefficient (n m : Nat) : Nat :=
  ((List.range (n+1)).map fun k =>
    if k≤m then Nat.choose (n+k) (2*k) * (Nat.choose (2*k) k)^2 * Nat.choose k (m-k)
    else 0).sum

def delannoyCoefficient (n k : Nat) : Nat := Nat.choose n k * Nat.choose (n+k) k

def squareCoefficient (n m : Nat) : Nat :=
  ((List.range (m+1)).map fun k =>
    delannoyCoefficient n k * delannoyCoefficient n (m-k)).sum

def claim_1 : Prop :=
  ∀ p ∈ oldPrimes, ∀ d<p, d%2=((p+1)/2)%2 → clearedBinomialSum p d % p^2 = 0

def claim_2 : Prop :=
  ∀ n : Fin 8, ∀ m : Fin 15,
    compositionCoefficient n.val m.val = squareCoefficient n.val m.val

end Audit.A1809
