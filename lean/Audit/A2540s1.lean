import Mathlib

set_option autoImplicit false

namespace Audit.A2540s1

def claim_1 : Prop := ∀ k : ℕ, Set.Infinite { p : ℕ × ℕ | p.2 ≠ 0 ∧ ∀ i : ℕ, i < k → Nat.Prime (p.1 + i * p.2) }

end Audit.A2540s1
