import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s15

def AuxIsEssentialSubmodule (R : Type) [Ring R] {M : Type} [AddCommGroup M]
    [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) : Prop :=
  ∀ L : Submodule Rᵐᵒᵖ M, L ≠ ⊥ → N ⊓ L ≠ ⊥

def AuxIsInjectiveRightModule (R : Type) [Ring R] (E : Type) [AddCommGroup E]
    [Module Rᵐᵒᵖ E] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (Y : Type) [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    (f : X →ₗ[Rᵐᵒᵖ] E) (g : X →ₗ[Rᵐᵒᵖ] Y),
    Function.Injective g → ∃ h : Y →ₗ[Rᵐᵒᵖ] E, h.comp g = f

def AuxIsInjectiveHull (R : Type) [Ring R] {M : Type} {E : Type}
    [AddCommGroup M] [AddCommGroup E] [Module Rᵐᵒᵖ M] [Module Rᵐᵒᵖ E]
    (i : M →ₗ[Rᵐᵒᵖ] E) : Prop :=
  Function.Injective i ∧
    AuxIsEssentialSubmodule R (LinearMap.range i) ∧
      AuxIsInjectiveRightModule R E

def AuxIsAutomorphismInvariant (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module Rᵐᵒᵖ E]
    (i : M →ₗ[Rᵐᵒᵖ] E),
    AuxIsInjectiveHull R i →
      ∀ (σ : E ≃ₗ[Rᵐᵒᵖ] E) (m : M), ∃ n : M, σ (i m) = i n

def AuxHasCancellationProperty (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module Rᵐᵒᵖ M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module Rᵐᵒᵖ A]
    (B : Type) [AddCommGroup B] [Module Rᵐᵒᵖ B]
    (e : (M × A) ≃ₗ[Rᵐᵒᵖ] (M × B)),
    Nonempty (A ≃ₗ[Rᵐᵒᵖ] B)

def AuxHasSubstitutionProperty (R : Type) [Ring R] (A : Type) [AddCommGroup A]
    [Module Rᵐᵒᵖ A] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (A1 H A2 K : Submodule Rᵐᵒᵖ X),
    IsCompl A1 H →
      IsCompl A2 K →
        Nonempty (↥A1 ≃ₗ[Rᵐᵒᵖ] A) →
          Nonempty (↥A2 ≃ₗ[Rᵐᵒᵖ] A) →
            ∃ C : Submodule Rᵐᵒᵖ X, IsCompl C H ∧ IsCompl C K

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M],
    AuxIsAutomorphismInvariant R M →
      AuxHasSubstitutionProperty R M →
        AuxHasCancellationProperty R M

end Audit.A3386s15
