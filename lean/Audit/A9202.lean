import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9202

def claim_1 : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (I : Finset ℕ) (E : (Ω → ℝ) → ℝ)
    (drEstimate : Ω → ℝ) (policyValue : ℝ) (deltaProduct : Ω → ℕ → ℝ),
    (I.card : ℝ)⁻¹ * |E (fun ω => ∑ i ∈ I, deltaProduct ω i)| =
      |E drEstimate - policyValue| ∧
    (∀ (X : Type) [Fintype X] (Eₓ : (X → ℝ) → ℝ)
      (delta : X → Ω → ℝ),
      (∀ x : X, ∀ ω₁ ω₂ : Ω, delta x ω₁ = delta x ω₂) →
      ∀ ω : Ω, |Eₓ (fun x => delta x ω)| = |E drEstimate - policyValue|)

end Audit.A9202
