import Mathlib

set_option autoImplicit false

namespace Audit.A1503

def claim_1 : Prop := ∀ (G : Type*) [Group G], (∃ a b : G, a * b ≠ b * a) → ∃ a b : G, a * b ≠ b * a ∧ a⁻¹ * (a * b) * a = b * a

end Audit.A1503
