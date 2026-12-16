import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s5

def InAdd (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T]
    (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∃ (I : Type) (i : N →ₗ[A] (I →₀ T)) (p : (I →₀ T) →ₗ[A] N),
    p.comp i = LinearMap.id

def InGen (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T]
    (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P),
    InAdd A T P ∧ ∃ f : P →ₗ[A] N, Function.Surjective f

def InPres (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T]
    (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∃ (T₀ T₁ : Type) (_ : AddCommGroup T₀) (_ : Module A T₀)
    (_ : AddCommGroup T₁) (_ : Module A T₁),
    InAdd A T T₀ ∧ InAdd A T T₁ ∧
      ∃ (g : T₁ →ₗ[A] T₀) (f : T₀ →ₗ[A] N),
        Function.Surjective f ∧ LinearMap.range g = LinearMap.ker f

def Ext1Zero (A : Type) [Ring A]
    (M : Type) [AddCommGroup M] [Module A M]
    (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module A E]
    (i : N →ₗ[A] E) (p : E →ₗ[A] M),
    Function.Injective i → Function.Surjective p →
      LinearMap.range i = LinearMap.ker p →
      ∃ s : M →ₗ[A] E, p.comp s = LinearMap.id

def IsExtProjectiveInGen (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T]
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  InGen A T M ∧ ∀ (N : Type) [AddCommGroup N] [Module A N],
    InGen A T N → Ext1Zero A M N

def IsQuasitilting (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T] : Prop :=
  (∀ (N : Type) [AddCommGroup N] [Module A N], InPres A T N ↔ InGen A T N) ∧
  IsExtProjectiveInGen A T T

def IsFinendo (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T] : Prop :=
  Module.Finite (Module.End A T) T

def IsLeftGenApprox (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T]
    {M : Type} [AddCommGroup M] [Module A M]
    {B : Type} [AddCommGroup B] [Module A B]
    (phi : M →ₗ[A] B) : Prop :=
  InGen A T B ∧ ∀ (X : Type) [AddCommGroup X] [Module A X],
    InGen A T X → ∀ f : M →ₗ[A] X, ∃ g : B →ₗ[A] X, g.comp phi = f

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A] (T : Type) [AddCommGroup T] [Module A T],
    (IsFinendo A T ∧ IsQuasitilting A T) ↔
      (IsExtProjectiveInGen A T T ∧
        ∃ (T₀ T₁ : Type) (_ : AddCommGroup T₀) (_ : Module A T₀)
          (_ : AddCommGroup T₁) (_ : Module A T₁),
          InAdd A T T₀ ∧ InAdd A T T₁ ∧
            ∃ (phi : A →ₗ[A] T₀) (psi : T₀ →ₗ[A] T₁),
              Function.Surjective psi ∧
              LinearMap.range phi = LinearMap.ker psi ∧
              IsLeftGenApprox A T phi)

end Audit.A2919s5
