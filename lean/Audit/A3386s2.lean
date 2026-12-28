import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3386s2

def IsEssentialSubmodule (S : Type) [Ring S] (X : Type)
    [AddCommGroup X] [Module S X] (N : Submodule S X) : Prop :=
  ∀ (L : Submodule S X), L ≠ ⊥ → L ⊓ N ≠ ⊥

def IsInjectiveModule (S : Type) [Ring S] (E : Type)
    [AddCommGroup E] [Module S E] : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module S X]
    (N : Submodule S X) (f : N →ₗ[S] E),
    ∃ (g : X →ₗ[S] E), ∀ (x : N), g (x : X) = f x

def IsInjectiveHullEmbedding (S : Type) [Ring S] (M E : Type)
    [AddCommGroup M] [Module S M] [AddCommGroup E] [Module S E]
    (i : M →ₗ[S] E) : Prop :=
  Function.Injective i ∧
  IsInjectiveModule S E ∧
  IsEssentialSubmodule S E (LinearMap.range i)

def IsAutomorphismInvariant (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module S E] (i : M →ₗ[S] E),
    IsInjectiveHullEmbedding S M E i →
    ∀ (a : E ≃ₗ[S] E) (x : E),
      x ∈ LinearMap.range i → a x ∈ LinearMap.range i

def IsIndependentFamily (S : Type) [Ring S] (A : Type)
    [AddCommGroup A] [Module S A] (I : Type)
    (A_i : I → Submodule S A) : Prop :=
  ∀ (s : Finset I) (x : I → A),
    (∀ i, i ∈ s → x i ∈ A_i i) →
    Finset.sum s (fun i => x i) = 0 →
    (∀ i, i ∈ s → x i = 0)

def IsInternalDirectSum (S : Type) [Ring S] (A : Type)
    [AddCommGroup A] [Module S A] (I : Type)
    (A_i : I → Submodule S A) : Prop :=
  IsIndependentFamily S A I A_i ∧ (⨆ i, A_i i) = ⊤

def IsDirectSumPair (S : Type) [Ring S] (A : Type)
    [AddCommGroup A] [Module S A] (P Q : Submodule S A) : Prop :=
  P ⊓ Q = ⊥ ∧ P ⊔ Q = ⊤

def HasExchangeProperty (S : Type) [Ring S] (M : Type)
    [AddCommGroup M] [Module S M] : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Module S A]
    (M' N : Submodule S A) (I : Type) (A_i : I → Submodule S A),
    IsDirectSumPair S A M' N →
    IsInternalDirectSum S A I A_i →
    Nonempty (↥M' ≃ₗ[S] M) →
    ∃ (B_i : I → Submodule S A),
      (∀ i, B_i i ≤ A_i i) ∧
      IsIndependentFamily S A I B_i ∧
      IsDirectSumPair S A M' (⨆ i, B_i i)

def claim_1 : Prop :=
  ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module (MulOpposite R) M],
    IsAutomorphismInvariant (MulOpposite R) M →
    HasExchangeProperty (MulOpposite R) M

end Audit.A3386s2
