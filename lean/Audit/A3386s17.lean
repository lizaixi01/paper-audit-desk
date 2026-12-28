import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s17

universe u v w

def IsEssential {S : Type u} [Ring S] {X : Type v} [AddCommGroup X] [Module S X]
    (N : Submodule S X) : Prop :=
  ∀ L : Submodule S X, L ≠ ⊥ → N ⊓ L ≠ ⊥

def IsInjectiveRight (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module (MulOpposite R) M] : Prop :=
  ∀ (I : Submodule (MulOpposite R) (MulOpposite R))
    (f : I →ₗ[MulOpposite R] M),
    ∃ g : MulOpposite R →ₗ[MulOpposite R] M, g.comp I.subtype = f

def IsAutomorphismInvariant (R : Type u) (M : Type v) [Ring R]
    [AddCommGroup M] [Module (MulOpposite R) M] : Prop :=
  ∀ (E : Type (max u v)) [AddCommGroup E] [Module (MulOpposite R) E]
    (e : M →ₗ[MulOpposite R] E),
    IsInjectiveRight R E →
    Function.Injective e →
    IsEssential (LinearMap.range e) →
    ∀ (σ : E ≃ₗ[MulOpposite R] E),
      ∀ x : E, x ∈ LinearMap.range e → σ x ∈ LinearMap.range e

def HasSubstitutionProperty (R : Type u) (A : Type v) [Ring R]
    [AddCommGroup A] [Module (MulOpposite R) A] : Prop :=
  ∀ (X : Type w) [AddCommGroup X] [Module (MulOpposite R) X]
    (A1 A2 H K : Submodule (MulOpposite R) X),
    IsCompl A1 H →
    IsCompl A2 K →
    Nonempty (A1 ≃ₗ[MulOpposite R] A) →
    Nonempty (A2 ≃ₗ[MulOpposite R] A) →
    ∃ C : Submodule (MulOpposite R) X, IsCompl C H ∧ IsCompl C K

def IsDirectlyFinite (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module (MulOpposite R) M] : Prop :=
  ¬ ∃ K : Submodule (MulOpposite R) M,
      K ≠ ⊤ ∧ (∃ L : Submodule (MulOpposite R) M, IsCompl K L) ∧
      Nonempty (M ≃ₗ[MulOpposite R] K)

def claim_1 : Prop :=
  ∀ (R : Type u) (M : Type v) [Ring R] [AddCommGroup M]
    [Module (MulOpposite R) M],
    IsAutomorphismInvariant R M →
    HasSubstitutionProperty.{u, v, w} R M →
    IsDirectlyFinite R M

end Audit.A3386s17
