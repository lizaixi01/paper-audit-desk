import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3132s12

noncomputable def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  σ.cycleType.card

def mulAlg {n : ℕ} (f g : Equiv.Perm (Fin n) → ℚ) : Equiv.Perm (Fin n) → ℚ :=
  fun σ => ∑ a : Equiv.Perm (Fin n), f a * g (a⁻¹ * σ)

def singleAlg {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) → ℚ :=
  fun σ => if σ = p then 1 else 0

noncomputable def omegaAlg (N n : ℕ) : Equiv.Perm (Fin n) → ℚ :=
  fun σ => (N : ℚ) ^ ((cycleCount σ : ℤ) - (n : ℤ))

def deltaAlg {n : ℕ} (x : Equiv.Perm (Fin n) → ℚ) : ℚ :=
  x 1

noncomputable def twoPointOriginal (n N1 N2 N3 : ℕ)
    (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n)) : ℚ :=
  ∑ μ₁ : Equiv.Perm (Fin n), ∑ μ₂ : Equiv.Perm (Fin n),
    (N1 : ℚ) ^ n * (N2 : ℚ) ^ n * (N3 : ℚ) ^ n *
      deltaAlg (mulAlg (singleAlg (μ₁ * σ₁ * μ₂ * τ₁⁻¹)) (omegaAlg N1 n)) *
      deltaAlg (mulAlg (singleAlg (μ₁ * σ₂ * μ₂ * τ₂⁻¹)) (omegaAlg N2 n)) *
      deltaAlg (mulAlg (singleAlg (μ₁ * σ₃ * μ₂ * τ₃⁻¹)) (omegaAlg N3 n))

def claim_1 : Prop :=
  ∀ (n N1 N2 N3 : ℕ) (σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : Equiv.Perm (Fin n)),
    twoPointOriginal n N1 N2 N3 σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ =
      (Nat.factorial n : ℚ) * ∑ μ : Equiv.Perm (Fin n),
        deltaAlg (mulAlg (mulAlg (singleAlg ((τ₁⁻¹ * τ₂)⁻¹ * μ⁻¹ * (σ₁⁻¹ * σ₂) * μ)) (omegaAlg N1 n)) (omegaAlg N2 n)) *
        deltaAlg (mulAlg (mulAlg (singleAlg ((τ₁⁻¹ * τ₃)⁻¹ * μ⁻¹ * (σ₁⁻¹ * σ₃) * μ)) (omegaAlg N1 n)) (omegaAlg N3 n))

end Audit.A3132s12
