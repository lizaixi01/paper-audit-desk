import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s16

def IsDirectSumPair (R : Type) [Ring R] {M : Type}
    [AddCommGroup M] [Module (MulOpposite R) M]
    (A B : Submodule (MulOpposite R) M) : Prop :=
  A ⊓ B = ⊥ ∧ A ⊔ B = ⊤

def HasInternalCancellationProperty (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module (MulOpposite R) M] : Prop :=
  ∀ (A1 B1 A2 B2 : Submodule (MulOpposite R) M),
    IsDirectSumPair R A1 B1 →
    IsDirectSumPair R A2 B2 →
    Nonempty (↥A1 ≃ₗ[MulOpposite R] ↥A2) →
    Nonempty (↥B1 ≃ₗ[MulOpposite R] ↥B2)

def HasSubstitutionProperty (R : Type) [Ring R] (A : Type)
    [AddCommGroup A] [Module (MulOpposite R) A] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module (MulOpposite R) M]
    (A1 H A2 K : Submodule (MulOpposite R) M),
    IsDirectSumPair R A1 H →
    IsDirectSumPair R A2 K →
    Nonempty (↥A1 ≃ₗ[MulOpposite R] A) →
    Nonempty (↥A2 ≃ₗ[MulOpposite R] A) →
    ∃ C : Submodule (MulOpposite R) M,
      IsDirectSumPair R C H ∧ IsDirectSumPair R C K

def IsInjectiveModule (R : Type) [Ring R] (E : Type)
    [AddCommGroup E] [Module (MulOpposite R) E] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module (MulOpposite R) X]
    (Y : Type) [AddCommGroup Y] [Module (MulOpposite R) Y]
    (f : X →ₗ[MulOpposite R] E) (i : X →ₗ[MulOpposite R] Y),
    Function.Injective i →
      ∃ g : Y →ₗ[MulOpposite R] E, ∀ x : X, g (i x) = f x

def IsEssentialSubmodule (R : Type) [Ring R] {M : Type} [AddCommGroup M]
    [Module (MulOpposite R) M] (N : Submodule (MulOpposite R) M) : Prop :=
  ∀ L : Submodule (MulOpposite R) M, L ≠ ⊥ → N ⊓ L ≠ ⊥

def IsInjectiveHull (R : Type) [Ring R] {M : Type} {E : Type}
    [AddCommGroup M] [Module (MulOpposite R) M]
    [AddCommGroup E] [Module (MulOpposite R) E]
    (i : M →ₗ[MulOpposite R] E) : Prop :=
  Function.Injective i ∧ IsInjectiveModule R E ∧
    IsEssentialSubmodule R (LinearMap.range i)

def IsAutomorphismInvariantModule (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module (MulOpposite R) M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module (MulOpposite R) E]
    (i : M →ₗ[MulOpposite R] E),
    IsInjectiveHull R i →
      ∀ (e : E ≃ₗ[MulOpposite R] E) (m : M),
        ∃ m' : M, e (i m) = i m'

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module (MulOpposite R) M],
    IsAutomorphismInvariantModule R M →
      (HasSubstitutionProperty R M → HasInternalCancellationProperty R M)

end Audit.A3386s16
