import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1785

def editionPrimes : List Nat := [3,5,7,11,13,17,19,23]

def central (j : Nat) : Int := Nat.choose (2*j) j

def clearedTen (h : Nat) : Int :=
  ((List.range (h+1)).map fun (j : Nat) =>
    (3*(j : Int)+1) * central j^3 * 16^(h-j)).sum

def clearedEleven (h : Nat) : Int :=
  ((List.range (h+1)).map fun (j : Nat) =>
    (-1 : Int)^j * (10*(j : Int)^2+6*(j : Int)+1) * central j^5 * 256^(h-j)).sum

def clearedTwelve (p : Nat) : Int :=
  ((List.range p).map fun (j : Nat) =>
    (-1 : Int)^j * (3*(j : Int)+1) * central j^3 * 8^(p-1-j)).sum

def paperCongruences (p : Nat) : Prop :=
  let h := (p-1)/2
  (clearedTen h - (p : Int)*16^h) % (p : Int)^3 = 0 ∧
  (3 < p → (clearedEleven h-(p : Int)^2*256^h) % (p : Int)^5 = 0) ∧
  (clearedTwelve p - (-1 : Int)^h * (p : Int) * 8^(p-1)) % (p : Int)^3 = 0

def claim_1 : Prop := ∀ p ∈ editionPrimes, paperCongruences p

end Audit.A1785
