import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1784

def editionPrimes : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43]

def paperCongruences (p : Nat) : Prop :=
  let h := (p-1)/2
  let sum := ((List.range (h+1)).map fun (j : Nat) =>
    (42*(j : Int)+5) * (Nat.choose (2*j) j : Int)^3 * 4096^(h-j)).sum
  (sum - 5*(p : Int)*(-1 : Int)^h*4096^h) % (p : Int)^4 = 0

def claim_1 : Prop := ∀ p ∈ editionPrimes, paperCongruences p

end Audit.A1784
