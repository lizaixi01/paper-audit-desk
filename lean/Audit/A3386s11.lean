import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s11

def HasCancellation (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module (MulOpposite R) M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module (MulOpposite R) A]
    (B : Type) [AddCommGroup B] [Module (MulOpposite R) B],
    Nonempty (M × A ≃ₗ[MulOpposite R] M × B) →
      Nonempty (A ≃ₗ[MulOpposite R] B)

def IsDirectlyFinite (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module (MulOpposite R) M] : Prop :=
  ¬ ∃ (N K : Submodule (MulOpposite R) M),
      IsCompl N K ∧ N ≠ ⊤ ∧ Nonempty (M ≃ₗ[MulOpposite R] N)

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module (MulOpposite R) M],
    HasCancellation R M → IsDirectlyFinite R M

end Audit.A3386s11
