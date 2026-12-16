import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s12

def inD (A : Type) [Ring A]
    (P₁ P₀ : Type) [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    (σ : P₁ →ₗ[A] P₀)
    (X : Type) [AddCommGroup X] [Module A X] : Prop :=
  ∀ g : P₁ →ₗ[A] X, ∃ f : P₀ →ₗ[A] X, f.comp σ = g

def isTorsionClassD (A : Type) [Ring A]
    (P₁ P₀ : Type) [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    (σ : P₁ →ₗ[A] P₀) : Prop :=
  (∀ (X Y : Type) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
      (p : X →ₗ[A] Y), Function.Surjective p → inD A P₁ P₀ σ X → inD A P₁ P₀ σ Y) ∧
  (∀ (X Y Z : Type) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
      [AddCommGroup Z] [Module A Z]
      (i : X →ₗ[A] Y) (p : Y →ₗ[A] Z),
      Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
      inD A P₁ P₀ σ X → inD A P₁ P₀ σ Z → inD A P₁ P₀ σ Y) ∧
  (∀ (I : Type) (X : I → Type) [∀ k, AddCommGroup (X k)] [∀ k, Module A (X k)],
      (∀ k, inD A P₁ P₀ σ (X k)) → inD A P₁ P₀ σ (DirectSum I X))

def inAdd (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T]
    (X : Type) [AddCommGroup X] [Module A X] : Prop :=
  ∃ (I : Type) (ι : X →ₗ[A] (I →₀ T)) (π : (I →₀ T) →ₗ[A] X), π.comp ι = LinearMap.id

def inGen (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T]
    (X : Type) [AddCommGroup X] [Module A X] : Prop :=
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module A Y),
    inAdd A T Y ∧ ∃ p : Y →ₗ[A] X, Function.Surjective p

def isLeftDApprox (A : Type) [Ring A]
    (P₁ P₀ : Type) [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    (σ : P₁ →ₗ[A] P₀)
    (M B : Type) [AddCommGroup M] [Module A M] [AddCommGroup B] [Module A B]
    (ϕ : M →ₗ[A] B) : Prop :=
  inD A P₁ P₀ σ B ∧
  ∀ (X : Type) [AddCommGroup X] [Module A X],
    inD A P₁ P₀ σ X → ∀ f : M →ₗ[A] X, ∃ g : B →ₗ[A] X, g.comp ϕ = f

def claim_1 : Prop :=
  ∀ (A : Type) [Ring A]
    (T : Type) [AddCommGroup T] [Module A T]
    (P₁ P₀ : Type) [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    [Module.Projective A P₁] [Module.Projective A P₀]
    (σ : P₁ →ₗ[A] P₀) (π : P₀ →ₗ[A] T),
    Function.Surjective π →
    LinearMap.range σ = LinearMap.ker π →
    ((∀ (X : Type) [AddCommGroup X] [Module A X],
        inGen A T X ↔ inD A P₁ P₀ σ X) ↔
     ((isTorsionClassD A P₁ P₀ σ ∧ inD A P₁ P₀ σ T) ∧
      (∃ (T₀ T₁ : Type) (_ : AddCommGroup T₀) (_ : Module A T₀)
          (_ : AddCommGroup T₁) (_ : Module A T₁)
          (ϕ : A →ₗ[A] T₀) (ψ : T₀ →ₗ[A] T₁),
        inAdd A T T₀ ∧ inAdd A T T₁ ∧
        LinearMap.range ϕ = LinearMap.ker ψ ∧
        Function.Surjective ψ ∧
        isLeftDApprox A P₁ P₀ σ A T₀ ϕ)))

end Audit.A2919s12
