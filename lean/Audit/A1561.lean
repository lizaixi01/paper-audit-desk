import Mathlib

set_option autoImplicit false

namespace Audit.A1561

def claim_1 : Prop := ∀ n : Nat, 20 ≤ n → n % 20 = 0 → 11 * (10 * n - 11) ≤ 110 * n

end Audit.A1561
