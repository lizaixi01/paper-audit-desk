import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8692

open scoped BigOperators

def IsMinimizerOn {p : ℕ} (X : Set (EuclideanSpace ℝ (Fin p)))
    (φ : EuclideanSpace ℝ (Fin p) → ℝ) (y : EuclideanSpace ℝ (Fin p)) : Prop :=
  y ∈ X ∧ ∀ x ∈ X, φ y ≤ φ x

def IsProj {p : ℕ} (X : Set (EuclideanSpace ℝ (Fin p)))
    (z y : EuclideanSpace ℝ (Fin p)) : Prop :=
  y ∈ X ∧ ∀ x ∈ X, ‖y - z‖ ≤ ‖x - z‖

def IsStronglyConvexOn {p : ℕ} (X : Set (EuclideanSpace ℝ (Fin p)))
    (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (μ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, f x ≥ f y + inner ℝ (grad y) (x - y) + (μ / 2) * ‖x - y‖ ^ 2

def HasLipschitzGradOn {p : ℕ} (X : Set (EuclideanSpace ℝ (Fin p)))
    (grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (L : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ‖grad y - grad x‖ ≤ L * ‖x - y‖

def HasBoundedGradOn {p : ℕ} (X : Set (EuclideanSpace ℝ (Fin p)))
    (grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (G : ℝ) : Prop :=
  ∀ x ∈ X, ‖grad x‖ ≤ G

def IsOGDStep {p : ℕ} (X : Set (EuclideanSpace ℝ (Fin p)))
    (grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (γ h : ℝ)
    (x_cur x_hat x_next : EuclideanSpace ℝ (Fin p)) : Prop :=
  IsProj X (x_cur - (1 / γ) • grad x_cur) x_hat ∧
  x_next = x_cur + h • (x_hat - x_cur)

def claim_1 : Prop :=
  ∀ (p : ℕ) (X : Set (EuclideanSpace ℝ (Fin p))),
    X.Nonempty → IsClosed X → Convex ℝ X →
    ∀ (x_t g : EuclideanSpace ℝ (Fin p)) (γ : ℝ), 0 < γ →
      (∃! y, IsProj X (x_t - (1 / γ) • g) y) ∧
      (∃! y, IsMinimizerOn X (fun x => inner ℝ g (x - x_t) + (γ / 2) * ‖x - x_t‖ ^ 2) y) ∧
      ∀ (x_hat x_tilde : EuclideanSpace ℝ (Fin p)),
        IsProj X (x_t - (1 / γ) • g) x_hat →
        IsMinimizerOn X (fun x => inner ℝ g (x - x_t) + (γ / 2) * ‖x - x_t‖ ^ 2) x_tilde →
        x_hat = x_tilde

def claim_2 : Prop :=
  ∀ (p : ℕ) (X : Set (EuclideanSpace ℝ (Fin p))),
    X.Nonempty → IsClosed X → Convex ℝ X →
    ∀ (f : EuclideanSpace ℝ (Fin p) → ℝ)
      (grad : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (μ L γ h : ℝ),
      (∀ x ∈ X, HasGradientAt f (grad x) x) →
      0 < μ → 0 ≤ L → 0 < γ → L ≤ γ → 0 < h → h ≤ 1 →
      IsStronglyConvexOn X f grad μ →
      HasLipschitzGradOn X grad L →
      ∀ (x_t x_hat x_next x_star : EuclideanSpace ℝ (Fin p)),
        x_t ∈ X →
        IsOGDStep X grad γ h x_t x_hat x_next →
        IsMinimizerOn X f x_star →
        let ρ := Real.sqrt (1 - h * μ / γ)
        0 ≤ ρ ∧ ρ < 1 ∧ ‖x_next - x_star‖ ≤ ρ * ‖x_t - x_star‖

def claim_3 : Prop :=
  ∀ (T p : ℕ), 1 ≤ T →
    ∀ (X : Set (EuclideanSpace ℝ (Fin p))),
      X.Nonempty → IsClosed X → Convex ℝ X →
      ∀ (f : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
        (grad : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (μ L γ h : ℝ),
        (∀ t ∈ Finset.Icc 1 T, ∀ x ∈ X, HasGradientAt (f t) (grad t x) x) →
        0 < μ → 0 ≤ L → 0 < γ → L ≤ γ → 0 < h → h ≤ 1 →
        (∀ t ∈ Finset.Icc 1 T, IsStronglyConvexOn X (f t) (grad t) μ) →
        (∀ t ∈ Finset.Icc 1 T, HasLipschitzGradOn X (grad t) L) →
        ∀ (x x_hat xStar : ℕ → EuclideanSpace ℝ (Fin p)),
          x 1 ∈ X →
          (∀ t ∈ Finset.Icc 1 T, IsOGDStep X (grad t) γ h (x t) (x_hat t) (x (t + 1))) →
          (∀ t ∈ Finset.Icc 1 T, IsMinimizerOn X (f t) (xStar t)) →
          let ρ := Real.sqrt (1 - h * μ / γ)
          let K₁ := (‖x 1 - xStar 1‖ - ρ * ‖x T - xStar T‖) / (1 - ρ)
          let K₂ := 1 / (1 - ρ)
          ∑ t ∈ Finset.Icc 1 T, ‖x t - xStar t‖ ≤
            K₁ * (∑ t ∈ Finset.Icc 2 T, ‖xStar t - xStar (t - 1)‖) + K₂

def claim_4 : Prop :=
  ∀ (T p : ℕ), 1 ≤ T →
    ∀ (X : Set (EuclideanSpace ℝ (Fin p))),
      X.Nonempty → IsClosed X → Convex ℝ X →
      ∀ (f : ℕ → EuclideanSpace ℝ (Fin p) → ℝ)
        (grad : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (μ L G γ h : ℝ),
        (∀ t ∈ Finset.Icc 1 T, ∀ x ∈ X, HasGradientAt (f t) (grad t x) x) →
        0 < μ → 0 ≤ L → 0 < G → 0 < γ → L ≤ γ → 0 < h → h ≤ 1 →
        (∀ t ∈ Finset.Icc 1 T, IsStronglyConvexOn X (f t) (grad t) μ) →
        (∀ t ∈ Finset.Icc 1 T, HasLipschitzGradOn X (grad t) L) →
        (∀ t ∈ Finset.Icc 1 T, HasBoundedGradOn X (grad t) G) →
        ∀ (x x_hat xStar : ℕ → EuclideanSpace ℝ (Fin p)),
          x 1 ∈ X →
          (∀ t ∈ Finset.Icc 1 T, IsOGDStep X (grad t) γ h (x t) (x_hat t) (x (t + 1))) →
          (∀ t ∈ Finset.Icc 1 T, IsMinimizerOn X (f t) (xStar t)) →
          let ρ := Real.sqrt (1 - h * μ / γ)
          let K₁ := (‖x 1 - xStar 1‖ - ρ * ‖x T - xStar T‖) / (1 - ρ)
          let K₂ := 1 / (1 - ρ)
          ∑ t ∈ Finset.Icc 1 T, (f t (x t) - f t (xStar t)) ≤
            G * K₁ * (∑ t ∈ Finset.Icc 2 T, ‖xStar t - xStar (t - 1)‖) + G * K₂

end Audit.A8692
