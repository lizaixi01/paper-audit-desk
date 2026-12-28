import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s7

def PaperIsEssentialSubmodule (S : Type) [Ring S] {M : Type} [AddCommGroup M] [Module S M]
    (N : Submodule S M) : Prop :=
  ∀ K : Submodule S M, K ≠ ⊥ → N ⊓ K ≠ ⊥

def PaperIsInjectiveModule (S : Type) [Ring S] (E : Type)
    [AddCommGroup E] [Module S E] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module S X]
    (Y : Type) [AddCommGroup Y] [Module S Y]
    (f : X →ₗ[S] Y),
    Function.Injective f →
    ∀ g : X →ₗ[S] E, ∃ h : Y →ₗ[S] E, h.comp f = g

def PaperIsInjectiveHull (S : Type) [Ring S] (M : Type) (E : Type)
    [AddCommGroup M] [Module S M] [AddCommGroup E] [Module S E]
    (i : M →ₗ[S] E) : Prop :=
  PaperIsInjectiveModule S E ∧
    Function.Injective i ∧
    PaperIsEssentialSubmodule S (LinearMap.range i)

def PaperIsAutomorphismInvariant (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module S E] (i : M →ₗ[S] E),
    PaperIsInjectiveHull S M E i →
    ∀ (f : E ≃ₗ[S] E) (x : M), ∃ y : M, i y = f (i x)

def PaperIsDirectlyFinite (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (A B : Submodule S M),
    IsCompl A B →
    Nonempty (A ≃ₗ[S] M) →
    B = ⊥

def PaperHasInternalCancellation (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (A1 B1 A2 B2 : Submodule S M),
    IsCompl A1 B1 →
    IsCompl A2 B2 →
    Nonempty (A1 ≃ₗ[S] A2) →
    Nonempty (B1 ≃ₗ[S] B2)

def PaperHasCancellation (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module S A]
    (B : Type) [AddCommGroup B] [Module S B],
    Nonempty ((M × A) ≃ₗ[S] (M × B)) →
    Nonempty (A ≃ₗ[S] B)

def PaperHasSubstitutionProperty (S : Type) [Ring S] (A : Type)
    [AddCommGroup A] [Module S A] : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module S N]
    (A1 H A2 K : Submodule S N),
    IsCompl A1 H →
    IsCompl A2 K →
    Nonempty (A1 ≃ₗ[S] A) →
    Nonempty (A2 ≃ₗ[S] A) →
    ∃ C : Submodule S N, IsCompl C H ∧ IsCompl C K

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module (MulOpposite R) M],
    PaperIsAutomorphismInvariant (MulOpposite R) M →
      ((PaperIsDirectlyFinite (MulOpposite R) M ↔
          PaperHasInternalCancellation (MulOpposite R) M) ∧
        ((PaperIsDirectlyFinite (MulOpposite R) M ↔
            PaperHasCancellation (MulOpposite R) M) ∧
          (PaperIsDirectlyFinite (MulOpposite R) M ↔
            PaperHasSubstitutionProperty (MulOpposite R) M)))

end Audit.A3386s7
