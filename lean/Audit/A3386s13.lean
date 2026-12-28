import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s13

def IsEssentialSubmodule (R : Type) [Ring R] {M : Type} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) : Prop :=
  ∀ (L : Submodule Rᵐᵒᵖ M), L ≠ ⊥ → N ⊓ L ≠ ⊥

def IsInjectiveRightModule (R : Type) [Ring R] (E : Type) [AddCommGroup E]
    [Module Rᵐᵒᵖ E] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (N : Submodule Rᵐᵒᵖ X) (f : ↥N →ₗ[Rᵐᵒᵖ] E),
    ∃ g : X →ₗ[Rᵐᵒᵖ] E, ∀ x : ↥N, g (x : X) = f x

def IsInjectiveHull (R : Type) [Ring R] {M E : Type}
    [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup E] [Module Rᵐᵒᵖ E]
    (i : M →ₗ[Rᵐᵒᵖ] E) : Prop :=
  Function.Injective i ∧ IsInjectiveRightModule R E ∧
    IsEssentialSubmodule R (LinearMap.range i)

def IsAutomorphismInvariant (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module Rᵐᵒᵖ E]
    (i : M →ₗ[Rᵐᵒᵖ] E),
    IsInjectiveHull R i →
    ∀ (σ : E ≃ₗ[Rᵐᵒᵖ] E) (m : M), ∃ n : M, σ (i m) = i n

def HasCancellationProperty (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [Module Rᵐᵒᵖ A]
    [AddCommGroup B] [Module Rᵐᵒᵖ B],
    Nonempty ((M × A) ≃ₗ[Rᵐᵒᵖ] (M × B)) →
    Nonempty (A ≃ₗ[Rᵐᵒᵖ] B)

def HasInternalCancellationProperty (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (A1 B1 : Submodule Rᵐᵒᵖ M)
    (A2 B2 : Type) [AddCommGroup A2] [Module Rᵐᵒᵖ A2]
    [AddCommGroup B2] [Module Rᵐᵒᵖ B2],
    A1 ⊔ B1 = ⊤ →
    A1 ⊓ B1 = ⊥ →
    Nonempty (M ≃ₗ[Rᵐᵒᵖ] (A2 × B2)) →
    Nonempty (↥A1 ≃ₗ[Rᵐᵒᵖ] A2) →
    Nonempty (↥B1 ≃ₗ[Rᵐᵒᵖ] B2)

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M],
    IsAutomorphismInvariant R M →
    HasCancellationProperty R M →
    HasInternalCancellationProperty R M

end Audit.A3386s13
