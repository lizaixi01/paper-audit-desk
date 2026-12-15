import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3912s1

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
    Matrix.det (Matrix.of fun i j => (a i ^ 2 - a i * a j + a j ^ 2)⁻¹) =
      (-1 : F) ^ ((q + 1) / 2) * (2 : F) ^ ((q - 2) / 3)

end Audit.A3912s1
