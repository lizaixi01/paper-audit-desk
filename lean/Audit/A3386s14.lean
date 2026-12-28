import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s14

def claimAuxAutomorphismInvariant (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (N : Submodule S M) (f : N →ₗ[S] M),
    Function.Injective f →
      ∃ g : M →ₗ[S] M, ∀ x : N, g (x : M) = f x

def claimAuxDirectlyFinite (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (N P : Submodule S M),
    IsCompl N P →
      Nonempty (N ≃ₗ[S] M) →
        P = ⊥

def claimAuxInternalCancellation (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (A₁ B₁ : Submodule S M)
    (A₂ B₂ : Type) [AddCommGroup A₂] [Module S A₂]
    [AddCommGroup B₂] [Module S B₂],
    IsCompl A₁ B₁ →
      Nonempty (A₁ ≃ₗ[S] A₂) →
        Nonempty (M ≃ₗ[S] A₂ × B₂) →
          Nonempty (B₁ ≃ₗ[S] B₂)

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type)
    [AddCommGroup M] [Module (MulOpposite R) M],
    claimAuxAutomorphismInvariant (MulOpposite R) M →
      claimAuxInternalCancellation (MulOpposite R) M →
        claimAuxDirectlyFinite (MulOpposite R) M

end Audit.A3386s14
