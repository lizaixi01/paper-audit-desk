import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s80

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n h : ℤ, 0 < h → 0 < n → h ∣ n → h ∣ (24 : ℤ) → IsCoprime (n / h - 1) h →
    ∀ a b c d : ℤ, a * d - b * ((n / h) * c) = 1 →
      ((a * c ≡ b * d [ZMOD h]) ↔
        ∃ ℓ : ℤ, IsCoprime ℓ h ∧ (a ≡ ℓ * d [ZMOD h]) ∧ (b ≡ ℓ [ZMOD h]))

end Audit.A2892s80
