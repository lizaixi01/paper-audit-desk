import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s13

noncomputable def kldiv {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def Fstar {n : ℕ} (τ : ℝ) (a : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ⨆ z : Fin n → ℝ, (∑ i, z i * u i) - τ * kldiv z a

noncomputable def Gstar {n : ℕ} (τ : ℝ) (b : Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ⨆ x : Fin n → ℝ, (∑ i, x i * v i) - τ * kldiv x b

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (a b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
      ∀ (τ : ℝ), 0 < τ →
        (∀ u : Fin n → ℝ,
          Fstar τ a u = τ * (∑ i, Real.exp (u i / τ) * a i) - ∑ i, a i) ∧
        (∀ v : Fin n → ℝ,
          Gstar τ b v = τ * (∑ i, Real.exp (v i / τ) * b i) - ∑ i, b i)

end Audit.A2710s13
