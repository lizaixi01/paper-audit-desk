import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s12

noncomputable def numCycles (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card + (n - σ.support.card)

noncomputable def gmul {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin n) → ℂ) : Equiv.Perm (Fin n) → ℂ :=
  fun x => f (σ⁻¹ * x)

noncomputable def algMul {n : ℕ} (f g : Equiv.Perm (Fin n) → ℂ) :
    Equiv.Perm (Fin n) → ℂ :=
  fun x => ∑ a : Equiv.Perm (Fin n), f a * g (a⁻¹ * x)

noncomputable def δg {n : ℕ} (f : Equiv.Perm (Fin n) → ℂ) : ℂ := f 1

noncomputable def Ωg (n N : ℕ) : Equiv.Perm (Fin n) → ℂ :=
  fun σ => ((N : ℂ) ^ ((numCycles n σ : ℤ) - (n : ℤ)))

noncomputable def corr (n N₁ N₂ N₃ : ℕ) (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n)) : ℂ :=
  ∑ μ₁ : Equiv.Perm (Fin n), ∑ μ₂ : Equiv.Perm (Fin n),
    ((N₁ : ℂ) ^ n * (N₂ : ℂ) ^ n * (N₃ : ℂ) ^ n) *
      δg (gmul (μ₁ * σ₁ * μ₂ * τ₁⁻¹) (Ωg n N₁)) *
      δg (gmul (μ₁ * σ₂ * μ₂ * τ₂⁻¹) (Ωg n N₂)) *
      δg (gmul (μ₁ * σ₃ * μ₂ * τ₃⁻¹) (Ωg n N₃))

def claim_1 : Prop :=
  ∀ (n N₁ N₂ N₃ : ℕ), n < N₁ → n < N₂ → n < N₃ →
    ∀ (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n)),
      corr n N₁ N₂ N₃ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ =
        ((Nat.factorial n : ℕ) : ℂ) *
          ∑ μ : Equiv.Perm (Fin n),
            δg (algMul
              (gmul ((τ₁⁻¹ * τ₂)⁻¹ * μ⁻¹ * (σ₁⁻¹ * σ₂) * μ) (Ωg n N₁))
              (Ωg n N₂)) *
            δg (algMul
              (gmul ((τ₁⁻¹ * τ₃)⁻¹ * μ⁻¹ * (σ₁⁻¹ * σ₃) * μ) (Ωg n N₁))
              (Ωg n N₃))

end Audit.A3132s12
