import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s5

def claim_1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (a : ℤ), 0 < m → Int.gcd a (m : ℤ) = 1 →
    ∀ u : (ZMod m)ˣ, (u : ZMod m) = (a : ZMod m) →
      (Odd m → (Equiv.Perm.sign (Units.mulLeft u) : ℤ) = jacobiSym a m) ∧
      (m % 4 = 2 → (Equiv.Perm.sign (Units.mulLeft u) : ℤ) = 1) ∧
      (m % 4 = 0 → (Equiv.Perm.sign (Units.mulLeft u) : ℤ) = (-1 : ℤ) ^ ((a - 1) / 2).toNat)

end Audit.A3912s5
