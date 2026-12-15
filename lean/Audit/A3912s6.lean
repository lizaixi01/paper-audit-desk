import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s6

def claim_1 : Prop :=
  ∀ (q : ℕ) (hq3 : q % 3 = 2) (hqodd : Odd q) (hpp : IsPrimePow q)
    (F : Type) [Field F] [Fintype F] (hF : Fintype.card F = q),
    letI : NeZero (q - 1) := ⟨by omega⟩
    letI : DecidableEq F := Classical.decEq F
    letI : DecidableEq Fˣ := Classical.decEq Fˣ
    ((Equiv.Perm.sign (Equiv.inv Fˣ) : ℤ)
      = (Equiv.Perm.sign (Equiv.neg (ZMod (q - 1))) : ℤ) ∧
    (Equiv.Perm.sign (Equiv.inv Fˣ) : ℤ) = (-1 : ℤ) ^ ((q + 1) / 2))

end Audit.A3912s6
