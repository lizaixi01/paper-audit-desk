import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s9

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    (∃ p r : ℕ, Nat.Prime p ∧ 0 < r ∧ Fintype.card F = p ^ r) →
    Odd (Fintype.card F) →
    Fintype.card F % 3 = 2 →
    ∀ a : Fin (Fintype.card F - 1) → F,
      Function.Injective a →
      (∀ x : F, x ≠ 0 ↔ ∃ i, a i = x) →
      ∏ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card F - 1) × Fin (Fintype.card F - 1) => t.1 < t.2), (a t.2 - a t.1) * (1 / a t.2 - 1 / a t.1) = 1

end Audit.A3912s9
