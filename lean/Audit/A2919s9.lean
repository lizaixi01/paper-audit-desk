import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2919s9

def claim_1 : Prop :=
  ∀ (A : Type*) [Ring A] (P₁ P₀ : Type*) [AddCommGroup P₁] [Module A P₁] 
    [AddCommGroup P₀] [Module A P₀] (σ : P₁ →ₗ[A] P₀),
    Module.Projective A P₁ → Module.Projective A P₀ →
    (∀ (X Y : Type*) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y],
      Function.Surjective (fun (f : P₀ →ₗ[A] Y) => f.comp σ) →
      Function.Surjective (fun (f : P₀ →ₗ[A] X) => f.comp σ) →
      Function.Surjective (fun (f : P₀ →ₗ[A] Y) => f.comp σ))

end Audit.A2919s9
