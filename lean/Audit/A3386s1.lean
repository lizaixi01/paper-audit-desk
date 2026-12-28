import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s1

universe u v w

def IsEssentialSubmodule {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  ∀ T : Submodule R M, T ≠ ⊥ → T ⊓ N ≠ ⊥

def IsInjectiveModule (R : Type u) (E : Type v)
    [Ring R] [AddCommGroup E] [Module R E] : Prop :=
  ∀ (I : Submodule R R) (f : I →ₗ[R] E),
    ∃ g : R →ₗ[R] E, ∀ x : I, g (x : R) = f x

def IsInjectiveHull {R : Type u} {M : Type v} {E : Type w}
    [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E]
    (ι : M →ₗ[R] E) : Prop :=
  Function.Injective ι ∧
    IsEssentialSubmodule (LinearMap.range ι) ∧
    IsInjectiveModule R E

def IsAutomorphismInvariant (A : Type u) (M : Type v)
    [Ring A] [AddCommGroup M] [Module (MulOpposite A) M] : Prop :=
  ∀ (E : Type (max u v)) [AddCommGroup E] [Module (MulOpposite A) E]
    (ι : M →ₗ[MulOpposite A] E),
    IsInjectiveHull ι →
      ∀ (f : E ≃ₗ[MulOpposite A] E) (x : M),
        ∃ y : M, f (ι x) = ι y

def Delta (A : Type u) (M : Type v)
    [Ring A] [AddCommGroup M] [Module (MulOpposite A) M] :
    Set (Module.End (MulOpposite A) M) :=
  {r | IsEssentialSubmodule (LinearMap.ker r)}

def IsMaximalLeftIdeal {R : Type u} [Ring R]
    (I : Submodule R R) : Prop :=
  I ≠ ⊤ ∧ ∀ J : Submodule R R, I < J → J = ⊤

def JacobsonRadicalSet (R : Type u) [Ring R] : Set R :=
  {x | ∀ I : Submodule R R, IsMaximalLeftIdeal I → x ∈ I}

def QuotientIsVonNeumannRegular (R : Type u) [Ring R] (J : Set R) : Prop :=
  ∀ r : R, ∃ s : R, (r - r * s * r) ∈ J

def IdempotentsLiftModulo (R : Type u) [Ring R] (J : Set R) : Prop :=
  ∀ e : R, (e * e - e) ∈ J →
    ∃ f : R, f * f = f ∧ (f - e) ∈ J

def claim_1 : Prop :=
  ∀ (A : Type u) (M : Type v)
    [Ring A] [AddCommGroup M] [Module (MulOpposite A) M],
    IsAutomorphismInvariant A M →
      Delta A M = JacobsonRadicalSet (Module.End (MulOpposite A) M) ∧
      QuotientIsVonNeumannRegular (Module.End (MulOpposite A) M)
        (JacobsonRadicalSet (Module.End (MulOpposite A) M)) ∧
      IdempotentsLiftModulo (Module.End (MulOpposite A) M)
        (JacobsonRadicalSet (Module.End (MulOpposite A) M))

end Audit.A3386s1
