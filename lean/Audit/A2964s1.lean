import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2964s1

open scoped ComplexConjugate

noncomputable def repCharacter {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (ρ : K → (W →ₗ[ℂ] W)) : K → ℂ :=
  fun a => LinearMap.trace ℂ W (ρ a)

def isTwistedRep {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (α : K → K → ℂ) (ρ : K → (W →ₗ[ℂ] W)) : Prop :=
  ∀ a c : K, ρ a * ρ c = α a c • ρ (a * c)

def isIrreducibleRep {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (ρ : K → (W →ₗ[ℂ] W)) : Prop :=
  ∀ U : Submodule ℂ W, (∀ a : K, ∀ w ∈ U, ρ a w ∈ U) → U = ⊥ ∨ U = ⊤

def claim_1 : Prop :=
  ∀ (K : Type*) [Group K] [Fintype K],
    ∀ α : K → K → ℂ,
      (∃ n : ℕ, 0 < n ∧ ∀ a b : K, (α a b) ^ n = 1) →
      (∀ a b c : K, α a b * α (a * b) c = α a (b * c) * α b c) →
      ∀ (W₁ : Type*) [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁],
        ∀ (ρ₁ : K → (W₁ →ₗ[ℂ] W₁)),
          isTwistedRep α ρ₁ → isIrreducibleRep ρ₁ →
      ∀ (W₂ : Type*) [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂],
        ∀ (ρ₂ : K → (W₂ →ₗ[ℂ] W₂)),
          isTwistedRep α ρ₂ → isIrreducibleRep ρ₂ →
      (1 / (Fintype.card K : ℂ)) *
          ∑ a : K, repCharacter ρ₁ a * conj (repCharacter ρ₂ a) =
        if repCharacter ρ₁ = repCharacter ρ₂ then 1 else 0

end Audit.A2964s1
