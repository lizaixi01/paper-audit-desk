import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s10

universe u v

def IsInternalCancellation (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (A1 B1 A2 B2 : Submodule R M),
    IsCompl A1 B1 →
    IsCompl A2 B2 →
    Nonempty (↥A1 ≃ₗ[R] ↥A2) →
    Nonempty (↥B1 ≃ₗ[R] ↥B2)

def IsDirectlyFinite (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] : Prop :=
  ¬ ∃ (N Q : Submodule R M),
      IsCompl N Q ∧ N ≠ ⊤ ∧ Nonempty (M ≃ₗ[R] ↥N)

def claim_1 : Prop :=
  ∀ (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module (MulOpposite R) M],
    IsInternalCancellation (MulOpposite R) M → IsDirectlyFinite (MulOpposite R) M

end Audit.A3386s10
