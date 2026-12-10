import Mathlib

set_option autoImplicit false

namespace Audit.A1416

def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n

def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10

end Audit.A1416
