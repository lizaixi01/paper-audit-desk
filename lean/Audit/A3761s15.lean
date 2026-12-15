import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s15

noncomputable def degreeProduct {V : Type*} [Fintype V] (d : V → ℕ)
    (lam : ℝ) : ℝ :=
  ∏ v, (1 + (d v : ℝ) * lam) ^ (1 / (d v : ℝ))

noncomputable def forwardProduct {V : Type*} [Fintype V] (d f : V → ℕ)
    (lam : ℝ) : ℝ :=
  ∏ v, (((f v : ℝ) + 1) * lam + 1) ^ (1 / ((f v : ℝ) + 1)) /
    (((d v : ℝ) + 1) * lam + 1) ^ (1 / ((d v : ℝ) + 1))

def claim_1 : Prop :=
  ∀ (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂]
    (Δ : ℕ) (lam : ℝ) (d₁ : V₁ → ℕ) (d₂ : V₂ → ℕ) (f : V₂ → ℕ),
    Fintype.card V₁ = Δ →
    0 < Δ →
    0 < lam →
    (∀ v, 0 < d₁ v) →
    (∀ v, d₁ v ≤ Δ) →
    (∀ v, 0 < d₂ v) →
    (∀ v, f v ≤ d₂ v) →
    degreeProduct d₁ lam +
        lam * forwardProduct d₂ f lam ≥
      (((Δ : ℝ) + 1) * lam + 1) ^ (1 / ((Δ : ℝ) + 1)) *
        degreeProduct d₁ lam

end Audit.A3761s15
