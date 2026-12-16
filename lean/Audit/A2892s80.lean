import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s80

def claim_1 : Prop :=
  ∀ n h a b c d : ℤ,
    0 < n →
    h ∣ Int.gcd n 24 →
    Int.gcd (n / h - 1) h = 1 →
    a * d - (n / h) * b * c = 1 →
    ((a * c ≡ b * d [ZMOD h]) ↔
      ∃ ell : ℤ, Int.gcd ell h = 1 ∧ a ≡ ell * d [ZMOD h] ∧ b ≡ ell [ZMOD h])

end Audit.A2892s80
