import Mathlib

set_option autoImplicit false

namespace Audit.A2495s12

def claim_1 : Prop := ∀ m : ℕ, ¬ ((m : ℤ) ≡ 0 [ZMOD 5]) → Int.gcd 11 ((3 : ℤ) ^ m - 1) = 1

end Audit.A2495s12
