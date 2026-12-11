import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A2368

def originalPrimes : List Nat := [3,5,11,13,17,19,23,29,31,37,41,43]

def firstSum (p : Nat) : Int := ((List.range ((p-1)/2+1)).map
  (fun (j : Nat) => (Nat.choose (2*j) j : Int)^3)).sum

def commonFactor (p : Nat) : Int := 4096^((p-1)/2)

def clearedSecondSum (p : Nat) : Int :=
  (-1 : Int)^((p-1)/2) * ((List.range ((p-1)/2+1)).map
    (fun (j : Nat) => (Nat.choose (2*j) j : Int)^3 * 4096^((p-1)/2-j))).sum

def sameResidue (p : Nat) : Prop :=
  (firstSum p * commonFactor p - clearedSecondSum p) % (p : Int)^2 = 0

def twoBranches (p : Nat) : Prop :=
  if ([3,5,6] : List Nat).contains (p%7) then firstSum p % (p : Int)^2 = 0
  else
    ((List.range (p+1)).any (fun c => (List.range (p+1)).any
      (fun d => decide (c*c+7*d*d=p)))) = true ∧
    ((List.range (p+1)).all (fun c => (List.range (p+1)).all (fun d =>
      decide (c*c+7*d*d=p → firstSum p % p = (4*(c : Int)^2) % p)))) = true

def paperResidues (p : Nat) : Prop := sameResidue p ∧ twoBranches p

def claim_1 : Prop :=
  ∀ p : Nat, p.Prime → p ≠ 2 → p ≠ 7 →
    sameResidue p ∧
    ((p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) → firstSum p % (p : Int)^2 = 0) ∧
    (∀ c d : Int, (p : Int) = c^2 + 7*d^2 →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      firstSum p % (p : Int) = (4*c^2) % (p : Int))

end Audit.A2368
