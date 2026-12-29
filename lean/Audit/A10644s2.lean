import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10644s2

open scoped BigOperators RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ogdSteps (T : ℕ) (X : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → E)
    (x u aux : ℕ → E) (μ L h γ : ℝ) : Prop :=
  Convex ℝ X ∧ x 1 ∈ X ∧ 0 < μ ∧ 0 ≤ L ∧ 0 < γ ∧ L ≤ γ ∧ 0 < h ∧ h ≤ 1 ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ T →
    (∀ a ∈ X, HasGradientWithinAt (f j) (g j a) X a) ∧
    (∀ a ∈ X, ∀ b ∈ X, f j b + ⟪g j b, a-b⟫ + (μ/2) * ‖a-b‖^2 ≤ f j a) ∧
    (∀ a ∈ X, ∀ b ∈ X, ‖g j b - g j a‖ ≤ L * ‖a-b‖) ∧
    u j ∈ X ∧ (∀ a ∈ X, f j (u j) ≤ f j a) ∧
    x j ∈ X ∧ aux j ∈ X ∧
    (let y := x j - (1/γ) • g j (x j)
     ∀ a ∈ X, ‖aux j - y‖ ≤ ‖a - y‖) ∧
    x (j+1) = x j + h • (aux j - x j)

noncomputable def variation (T : ℕ) (u : ℕ → E) : ℝ :=
  ∑ j ∈ Finset.Icc 2 T, ‖u j - u (j-1)‖

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℕ) (X : Set E) (f : ℕ → E → ℝ) (g : ℕ → E → E)
    (x u aux : ℕ → E) (μ L h γ ρ G : ℝ),
    0 < T → ogdSteps T X f g x u aux μ L h γ →
    0 ≤ ρ → ρ < 1 → ρ^2 = 1 - h*μ/γ →
    0 < G → (∀ j : ℕ, 1 ≤ j → j ≤ T → ∀ a ∈ X, ‖g j a‖ ≤ G) →
    let K₁ := (‖x 1 - u 1‖ - ρ * ‖x T - u T‖) / (1-ρ)
    let K₂ := 1 / (1-ρ)
    (∑ j ∈ Finset.Icc 1 T, f j (x j)) - (∑ j ∈ Finset.Icc 1 T, f j (u j)) ≤
      G * K₁ * variation T u + G * K₂

end Audit.A10644s2
