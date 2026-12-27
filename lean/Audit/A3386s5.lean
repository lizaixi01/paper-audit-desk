import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s5

def IsDirectSummand (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∃ K : Submodule R M, N ⊓ K = ⊥ ∧ N ⊔ K = ⊤

def DirectlyFiniteModule (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (N : Submodule R M), IsDirectSummand R M N → ∀ (e : M ≃ₗ[R] N), N = ⊤

def IsEssentialSubmodule (R M : Type) [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ (U : Submodule R M), U ≠ ⊥ → N ⊓ U ≠ ⊥

def IsInjectiveModule (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module R X] (N : Submodule R X)
    (f : N →ₗ[R] M), ∃ g : X →ₗ[R] M, ∀ x : N, g x = f x

def IsInjectiveHull (R M E : Type) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] (ι : M →ₗ[R] E) : Prop :=
  Function.Injective ι ∧
    IsEssentialSubmodule R E (LinearMap.range ι) ∧
    IsInjectiveModule R E

def AutomorphismInvariant (R M E : Type) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] (ι : M →ₗ[R] E) : Prop :=
  ∀ (σ : E ≃ₗ[R] E) (x : M), ∃ y : M, σ (ι x) = ι y

def claim_1 : Prop :=
  ∀ (R M E : Type) [Ring R] [AddCommGroup M] [Module (MulOpposite R) M]
    [AddCommGroup E] [Module (MulOpposite R) E] (ι : M →ₗ[MulOpposite R] E),
    IsInjectiveHull (MulOpposite R) M E ι →
    AutomorphismInvariant (MulOpposite R) M E ι →
    DirectlyFiniteModule (MulOpposite R) M →
    DirectlyFiniteModule (MulOpposite R) E

end Audit.A3386s5
