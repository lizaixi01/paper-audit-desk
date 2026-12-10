import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1798

def absoluteBinomialSum (n power : Nat) : Int :=
  ((List.range (2*n+1)).map fun i =>
    ((List.range (2*n+1)).map fun j =>
      (Int.ofNat (Nat.choose (2*n) i * Nat.choose (2*n) j)) *
        (Int.ofNat (((i : Int)-(n : Int))^power-((j : Int)-(n : Int))^power).natAbs)).sum).sum

def verifyBoth (n : Nat) : Prop :=
  let x := Int.ofNat n
  let c := Int.ofNat (Nat.choose (4*n) (2*n))
  absoluteBinomialSum n 3*(4*x-1)=2*x^2*(5*x-2)*c ∧
    absoluteBinomialSum n 5*(4*x-1)*(4*x-3)=2*x^2*(43*x^3-70*x^2+36*x-6)*c

def claim_1 : Prop := ∀ i : Fin 12, verifyBoth (i.val+1)

end Audit.A1798
