import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2495s13

def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m → m % 5 ≠ 0 →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
      (∀ t : F, t ≠ 0 → ∃ β : F, β ≠ 0 ∧ t = β ^ 11) ∧
      (∀ t : F, t ≠ 0 → t ≠ -1 → ∃ θ β : F, t + 1 = θ ^ 11 ∧ t = β ^ 11 ∧ θ ^ 11 = β ^ 11 + 1)

end Audit.A2495s13
