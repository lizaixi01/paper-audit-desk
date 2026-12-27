import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s3

universe u v w

def claimIsIdempotent {A : Type u} [Mul A] (a : A) : Prop :=
  a * a = a

def claimIsCleanRing (A : Type u) [Ring A] : Prop :=
  ∀ a : A, ∃ e t : A, claimIsIdempotent e ∧ IsUnit t ∧ a = e + t

def claimIsInjectiveModule (R : Type u) [Ring R] (E : Type w)
    [AddCommGroup E] [Module R E] : Prop :=
  ∀ (A : Type (max u w)) [AddCommGroup A] [Module R A]
    (B : Type (max u w)) [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (g : A →ₗ[R] E),
      Function.Injective f →
        ∃ h : B →ₗ[R] E, ∀ a : A, h (f a) = g a

def claimIsInjectiveHullEmbedding {R : Type u} [Ring R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {E : Type w} [AddCommGroup E] [Module R E]
    (j : M →ₗ[R] E) : Prop :=
  Function.Injective j ∧
    claimIsInjectiveModule (R := R) (E := E) ∧
      (∀ T : Submodule R E, LinearMap.range j ⊓ T = ⊥ → T = ⊥)

def claimIsAutomorphismInvariant {R : Type u} [Ring R]
    {M : Type v} [AddCommGroup M] [Module R M] : Prop :=
  ∀ (E : Type (max u v)) [AddCommGroup E] [Module R E]
    (j : M →ₗ[R] E),
      claimIsInjectiveHullEmbedding (R := R) (M := M) (E := E) j →
        ∀ (a : E →ₗ[R] E), Function.Bijective a →
          ∀ x : M, ∃ y : M, a (j x) = j y

def claim_1 : Prop :=
  ∀ (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module (MulOpposite R) M],
      claimIsAutomorphismInvariant (R := MulOpposite R) (M := M) →
        claimIsCleanRing (Module.End (MulOpposite R) M)

end Audit.A3386s3
