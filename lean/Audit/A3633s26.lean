import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s26

noncomputable def paperLoss {X : Type*} (D D' : X → ℝ) (x : X) : ℝ :=
  Real.log (D x / D' x)

noncomputable def paperExpectation {X : Type*} [Fintype X]
    (D : X → ℝ) (f : X → ℝ) : ℝ :=
  ∑ x, D x * f x

noncomputable def paperSubgaussian {X : Type*} [Fintype X]
    (P : X → ℝ) (L : X → ℝ) (τ : ℝ) : Prop :=
  ∀ lam : ℝ,
    paperExpectation P (fun x => Real.exp (lam * L x)) ≤
      Real.exp (lam ^ 2 * τ ^ 2 / 2)

noncomputable def paperDsubG {X : Type*} [Fintype X]
    (D D' : X → ℝ) (μ τ : ℝ) : Prop :=
  (∀ x, D x = 0 ↔ D' x = 0) ∧
  paperExpectation D (paperLoss D D') ≤ μ ∧
  paperSubgaussian D
    (fun x => paperLoss D D' x - paperExpectation D (paperLoss D D')) τ

noncomputable def claim_1 : Prop :=
  ∀ (X : Type*) [Fintype X] (D D' D'' : X → ℝ)
    (μ₁ τ₁ μ₂ τ₂ τ lam : ℝ),
    (∀ x, 0 ≤ D x) → (∀ x, 0 ≤ D' x) → (∀ x, 0 ≤ D'' x) →
    (∑ x, D x = 1) → (∑ x, D' x = 1) → (∑ x, D'' x = 1) →
    paperDsubG D D' μ₁ τ₁ →
    paperDsubG D' D μ₁ τ₁ →
    paperDsubG D' D'' μ₂ τ₂ →
    paperDsubG D'' D' μ₂ τ₂ →
    τ₁ ≤ τ → τ₂ ≤ τ → τ ≤ 1 / 4 →
    μ₁ ≤ τ ^ 2 / 2 → μ₂ ≤ τ ^ 2 / 2 →
    |lam| < 1 / (8 * Real.sqrt τ) →
    (∑' k : ℕ,
      if 3 ≤ k then
        lam ^ k / (Nat.factorial k : ℝ) *
          paperExpectation D (fun x => (paperLoss D D'' x) ^ k)
      else 0) ≤
      33 * τ₁ ^ (2.5 : ℝ) * lam ^ 2 +
        32 * τ₂ ^ (2.5 : ℝ) * lam ^ 2 ∧
    33 * τ₁ ^ (2.5 : ℝ) * lam ^ 2 +
        32 * τ₂ ^ (2.5 : ℝ) * lam ^ 2 ≤
      55 * τ ^ (2.5 : ℝ) * lam ^ 2

end Audit.A3633s26
