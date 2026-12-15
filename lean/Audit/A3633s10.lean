import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s10

open MeasureTheory Real Set

noncomputable def gaussDensity (m σ : ℝ) : ℝ → ℝ :=
  fun y => Real.exp (-((y - m)^2) / (2 * σ^2)) / (Real.sqrt (2 * Real.pi) * σ)

def Adj {α : Type} {n : ℕ} (x y : Fin n → α) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j

noncomputable def sens {α : Type} {n : ℕ} (f : (Fin n → α) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : Fin n → α, Adj x y ∧ r = |f x - f y|}

noncomputable def gaussMech {α : Type} {n : ℕ} (f : (Fin n → α) → ℝ) (σ : ℝ) (x : Fin n → α) : ℝ → ℝ :=
  gaussDensity (f x) σ

noncomputable def lossDens (p q : ℝ → ℝ) : ℝ → ℝ :=
  fun y => Real.log (p y / q y)

noncomputable def expectedLoss (p q : ℝ → ℝ) : ℝ :=
  ∫ y, p y * lossDens p q y ∂volume

noncomputable def subgDivergence (p q : ℝ → ℝ) (μ τ : ℝ) : Prop :=
  expectedLoss p q ≤ μ ∧
    ∀ lam : ℝ,
      ∫ y, p y * Real.exp (lam * (lossDens p q y - expectedLoss p q)) ∂volume
        ≤ Real.exp (lam^2 * τ^2 / 2)

def claim_1 : Prop :=
  ∀ (α : Type) (n : ℕ) (f : (Fin n → α) → ℝ) (σ : ℝ),
    0 < σ →
      ∀ (s : ℕ) (x y : Fin n → α),
        {i : Fin n | x i ≠ y i}.ncard = s →
          subgDivergence (gaussMech f σ x) (gaussMech f σ y)
            (((s * sens f / σ)^2) / 2) (s * sens f)

end Audit.A3633s10
