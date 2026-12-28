import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s19

def IsDirectlyFiniteRing (A : Type*) [Ring A] : Prop :=
  ∀ x y : A, x * y = 1 → y * x = 1

def IsDirectlyFiniteModule (R : Type*) (M : Type*) [Ring R] [AddCommGroup M]
    [Module (MulOpposite R) M] : Prop :=
  ∀ (N K : Submodule (MulOpposite R) M),
    N ⊓ K = ⊥ → N ⊔ K = ⊤ → N ≠ ⊤ →
      ¬ Nonempty (M ≃ₗ[MulOpposite R] N)

def claim_1 : Prop :=
  ∀ (R : Type*) (M : Type*) [Ring R] [AddCommGroup M]
    [Module (MulOpposite R) M],
    IsDirectlyFiniteModule R M ↔
      IsDirectlyFiniteRing (Module.End (MulOpposite R) M)

end Audit.A3386s19
