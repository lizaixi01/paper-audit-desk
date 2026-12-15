import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s80

def claim_1 : Prop :=
  ∀ n h a b c d : ℤ,
    1 ≤ n →
    1 ≤ h →
    h ∣ n →
    h ∣ 24 →
    Nat.Coprime (Int.natAbs (n / h - 1)) (Int.natAbs h) →
    a * d - (n / h) * b * c = 1 →
    ((a * c ≡ b * d [ZMOD h]) ↔
      ∃ ℓ : ℤ,
        Nat.Coprime (Int.natAbs ℓ) (Int.natAbs h) ∧
        a ≡ ℓ * d [ZMOD h] ∧
        b ≡ ℓ [ZMOD h])

end Audit.A2892s80
