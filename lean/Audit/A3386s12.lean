import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s12

def paperInjective (S : Type) [Ring S] (E : Type) [AddCommGroup E] [Module S E] : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    (i : X →ₗ[S] Y), Function.Injective i →
    ∀ (f : X →ₗ[S] E), ∃ g : Y →ₗ[S] E, g.comp i = f

def paperEssentialSubmodule (S : Type) [Ring S] {M : Type} [AddCommGroup M] [Module S M]
    (N : Submodule S M) : Prop :=
  ∀ P : Submodule S M, P ≠ ⊥ → N ⊓ P ≠ ⊥

def paperInjectiveHull (S : Type) [Ring S] (M E : Type)
    [AddCommGroup M] [Module S M] [AddCommGroup E] [Module S E]
    (ι : M →ₗ[S] E) : Prop :=
  paperInjective S E ∧ Function.Injective ι ∧ paperEssentialSubmodule S (LinearMap.range ι)

def paperAutomorphismInvariant (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module S E] (ι : M →ₗ[S] E),
    paperInjectiveHull S M E ι →
    ∀ (σ : E ≃ₗ[S] E) (m : M), σ (ι m) ∈ LinearMap.range ι

def paperHasCancellationProperty (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B],
    Nonempty ((M × A) ≃ₗ[S] (M × B)) → Nonempty (A ≃ₗ[S] B)

def paperDirectlyFinite (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ¬ ∃ (N K : Submodule S M),
    N ⊓ K = ⊥ ∧ N ⊔ K = ⊤ ∧ N ≠ ⊤ ∧ Nonempty (N ≃ₗ[S] M)

def claim_1 : Prop :=
  ∀ (R M : Type) [Ring R] [AddCommGroup M] [Module (MulOpposite R) M],
    paperAutomorphismInvariant (MulOpposite R) M →
    paperHasCancellationProperty (MulOpposite R) M →
    paperDirectlyFinite (MulOpposite R) M

end Audit.A3386s12
