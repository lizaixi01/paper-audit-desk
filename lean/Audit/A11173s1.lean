import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11173s1

open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def gap31 (h : E → ℝ) (H : E → E) (y x : E) : ℝ :=
  h y - h x - ⟪H x, y-x⟫

def rel31 (Q : Set E) (f h : E → ℝ) (F H : E → E) (L μ : ℝ) : Prop :=
  ∀ x ∈ intrinsicInterior ℝ Q, ∀ y ∈ intrinsicInterior ℝ Q,
    μ * gap31 h H y x ≤ gap31 f F y x ∧ gap31 f F y x ≤ L * gap31 h H y x

noncomputable def model31 (f h : E → ℝ) (F H : E → E) (L : ℝ) (v y : E) :=
  f v + ⟪F v, y-v⟫ + L * gap31 h H y v

def printed31 (L μ D : ℝ) (k : ℕ) (b : ℝ) : Prop :=
  if μ = 0 then b = L / k * D
  else L - μ ≠ 0 ∧ (1 + μ/(L-μ))^k - 1 ≠ 0 ∧ b = μ * D / ((1 + μ/(L-μ))^k - 1)

def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (f h : E → ℝ) (F H : E → E) (L μ : ℝ) (u : ℕ → E),
    IsClosed Q → Convex ℝ Q → ConvexOn ℝ Q f → ConvexOn ℝ Q h →
    (∀ x ∈ Q, HasGradientWithinAt f (F x) Q x ∧ HasGradientWithinAt h (H x) Q x) →
    0 < L → 0 ≤ μ → rel31 Q f h F H L μ →
    (∀ i, u i ∈ Q) →
    (∀ i, ∀ y ∈ Q, model31 f h F H L (u i) (u (i+1)) ≤ model31 f h F H L (u i) y) →
    Antitone (fun i => f (u i)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Q,
      ∃ b : ℝ, printed31 L μ (gap31 h H x (u 0)) k b ∧ f (u k) - f x ≤ b ∧
        b ≤ (L-μ) / k * gap31 h H x (u 0)

end Audit.A11173s1
