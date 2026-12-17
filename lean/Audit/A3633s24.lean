import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s24

noncomputable def paperKL (X : Type*) (D D'' : X → ℝ) : ℝ :=
  ∑' x, D x * Real.log (D x / D'' x)

noncomputable def paperLoss (X : Type*) (D D'' : X → ℝ) (x : X) : ℝ :=
  Real.log (D x / D'' x)

def paperProb (X : Type*) (D : X → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ (∑' x, D x) = 1

def paperSubgaussian (X : Type*) (D : X → ℝ) (f : X → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
  ∀ lam : ℝ, (∑' x, D x * Real.exp (lam * f x)) ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)

noncomputable def paperStandard (X : Type*) (D : X → ℝ) (f : X → ℝ) : ℝ :=
  sInf {σ : ℝ | paperSubgaussian X D f σ}

def paperDsubG (X : Type*) (D D'' : X → ℝ) (μ τ : ℝ) : Prop :=
  (∀ x, D x = 0 ↔ D'' x = 0) ∧
  paperKL X D D'' ≤ μ ∧
  (∃ σ : ℝ, paperSubgaussian X D (fun x => paperLoss X D D'' x - paperKL X D D'') σ) ∧
  paperStandard X D (fun x => paperLoss X D D'' x - paperKL X D D'') ≤ τ

def claim_1 : Prop :=
  ∀ (X : Type*) (D D' D'' : X → ℝ) (μ₁ μ₂ τ₁ τ₂ τ : ℝ),
    paperProb X D →
    paperProb X D' →
    paperProb X D'' →
    paperDsubG X D D' μ₁ τ₁ →
    paperDsubG X D' D μ₁ τ₁ →
    paperDsubG X D' D'' μ₂ τ₂ →
    paperDsubG X D'' D' μ₂ τ₂ →
    τ₁ ≤ τ →
    τ₂ ≤ τ →
    0 < τ →
    τ ≤ 1 / 4 →
    μ₁ ≤ τ ^ 2 / 2 →
    μ₂ ≤ τ ^ 2 / 2 →
    ∀ lam : ℝ, |lam| < 1 / (8 * Real.sqrt τ) →
      (∑' k : ℕ, if 3 ≤ k then
          (lam ^ k / (Nat.factorial k : ℝ)) *
            (∑' x, D x * (paperLoss X D D'' x) ^ k)
        else 0)
        ≤ (33 * Real.rpow τ₁ (2.5 : ℝ) * lam ^ 2) +
            (32 * Real.rpow τ₂ (2.5 : ℝ) * lam ^ 2) ∧
      (33 * Real.rpow τ₁ (2.5 : ℝ) * lam ^ 2) +
          (32 * Real.rpow τ₂ (2.5 : ℝ) * lam ^ 2)
        ≤ 55 * Real.rpow τ (2.5 : ℝ) * lam ^ 2

end Audit.A3633s24
