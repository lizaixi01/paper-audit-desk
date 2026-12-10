import Mathlib

set_option autoImplicit false

namespace Audit.A1423

def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n

def claim_2 : Prop := ∀ m : ℕ, m * m < 10

end Audit.A1423
