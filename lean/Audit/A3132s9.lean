import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s9

def groupDelta (n : ℕ) (g : Equiv.Perm (Fin n)) : ℚ :=
  if g = 1 then 1 else 0

def Z4col (n : ℕ) : ℚ :=
  let S := Equiv.Perm (Fin n)
  let S4 := Equiv.Perm (Fin 4)
  let sigmas := List.replicate 4 S
  (1 / (24^2 * (n.factorial : ℚ)^2)) *
  ∑ γ₁ : S, ∑ γ₂ : S, ∑ σ : Fin 4 → S,
  ∑ α : S4, ∑ β : S4,
  (∏ k : Fin 4, groupDelta n (γ₁ * σ (α k) * γ₂ * (σ (β k))⁻¹))

def claim_1 : Prop :=
  ∀ (n : ℕ),
  let S := Equiv.Perm (Fin n)
  let δ := groupDelta n
  let nfac := (n.factorial : ℚ)
  let term1 := (1 / (24 * nfac)) *
    ∑ γ : S, ∑ σ₂ : S, ∑ σ₃ : S, ∑ σ₄ : S,
    δ (γ⁻¹ * σ₂ * γ * σ₂⁻¹) *
    δ (γ⁻¹ * σ₃ * γ * σ₃⁻¹) *
    δ (γ⁻¹ * σ₄ * γ * σ₄⁻¹)
  let term2 := (1 / (4 * nfac)) *
    ∑ γ : S, ∑ σ₁ : S, ∑ σ₂ : S,
    δ (γ * σ₁ * γ⁻¹ * σ₁⁻¹) *
    δ (γ^2 * σ₂ * (γ^2)⁻¹ * σ₂⁻¹)
  let term3 := (1 / (3 * nfac)) *
    ∑ γ : S, ∑ σ : S,
    δ (γ^3 * σ * (γ^3)⁻¹ * σ⁻¹)
  let term4 := (1 / (8 * nfac)) *
    ∑ γ : S, ∑ σ₁ : S, ∑ σ₂ : S,
    δ (σ₁^2 * γ^2) *
    δ (γ^2 * σ₂ * (γ^2)⁻¹ * σ₂⁻¹)
  let term5 := (1 / (4 * nfac)) *
    ∑ γ : S, ∑ σ : S,
    δ (σ^4 * γ^4)
  Z4col n = term1 + term2 + term3 + term4 + term5

end Audit.A3132s9
