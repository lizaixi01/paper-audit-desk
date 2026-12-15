import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s7

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q p r : ℕ) (a : Fin (q - 1) → F),
    Fintype.card F = q →
    Nat.Prime p →
    CharP F p →
    0 < r →
    q = p ^ r →
    Odd q →
    q % 3 = 2 →
    Function.Injective a →
    (∀ i, a i ≠ 0) →
    (∀ x : F, x ≠ 0 → ∃ i, a i = x) →
    ∏ j : Fin (q - 1), a j = -1

end Audit.A3912s7
