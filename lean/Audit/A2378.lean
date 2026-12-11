import Mathlib.Data.Nat.GCD.Basic

set_option autoImplicit false

namespace Audit.A2378

def oneDivides (n x y z : Nat) : Prop :=
  x % n = 0 ∧ Nat.gcd n y = 1 ∧ Nat.gcd n z = 1

def twoDivide (n x y z : Nat) : Prop :=
  Nat.gcd n x = 1 ∧ y % n = 0 ∧ z % n = 0

def eitherType (n x y z : Nat) : Prop :=
  oneDivides n x y z ∨ oneDivides n y x z ∨ oneDivides n z x y ∨
    twoDivide n x y z ∨ twoDivide n y x z ∨ twoDivide n z x y

def claim_1 : Prop :=
  ∀ m : Nat, m % 2 = 1 → ∀ x y z : Nat, 0 < x → 0 < y → 0 < z →
    4*x*y*z = m^2*(x*y+x*z+y*z) → ¬ eitherType (m^2) x y z

end Audit.A2378
