import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11173s2

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def gap32 (h : E → ℝ) (H : E → E) (y x : E) : ℝ :=
  h y - h x - ⟪H x, y-x⟫

def rel32 (Q : Set E) (f h : E → ℝ) (F H : E → E) (L μ : ℝ) : Prop :=
  ∀ x ∈ intrinsicInterior ℝ Q, ∀ y ∈ intrinsicInterior ℝ Q,
    μ * gap32 h H y x ≤ gap32 f F y x ∧ gap32 f F y x ≤ L * gap32 h H y x

noncomputable def weight32 (L μ : ℝ) (i : ℕ) := (1/(L-μ)) * (L/(L-μ))^i

noncomputable def psi32 (f h : E → ℝ) (F H : E → E) (L μ : ℝ)
    (u : ℕ → E) (k : ℕ) (x : E) :=
  h x + ∑ i ∈ Finset.range k, weight32 L μ i *
    (f (u i) + ⟪F (u i), x - u i⟫ + μ * gap32 h H x (u i))

noncomputable def bound32 (L μ hx : ℝ) (k : ℕ) :=
  if μ = 0 then L * hx / k else μ * hx / ((1 + μ/(L-μ))^k - 1)

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (f h : E → ℝ) (F H : E → E) (L μ : ℝ) (u : ℕ → E),
    IsClosed Q → Convex ℝ Q → ConvexOn ℝ Q f → ConvexOn ℝ Q h →
    (∀ x ∈ Q, HasGradientWithinAt f (F x) Q x ∧ HasGradientWithinAt h (H x) Q x) →
    0 ≤ μ → μ < L → rel32 Q f h F H L μ →
    (∀ i, u i ∈ Q) → h (u 0) = 0 → (∀ x ∈ Q, h (u 0) ≤ h x) →
    (∀ i, ∀ x ∈ Q, psi32 f h F H L μ u (i+1) (u (i+1)) ≤ psi32 f h F H L μ u (i+1) x) →
    ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Q,
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ (∀ j : ℕ, 1 ≤ j → j ≤ k → f (u i) ≤ f (u j)) ∧
        f (u i) - f x ≤ bound32 L μ (h x) k) ∧
      bound32 L μ (h x) k ≤ (L-μ) / k * h x

end Audit.A11173s2
