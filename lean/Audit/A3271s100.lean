import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s100

def AbsContOnSeg (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∀ i, a ≤ u i ∧ u i ≤ v i ∧ v i ≤ b) →
    (∀ i j, i ≠ j → v i ≤ u j ∨ v j ≤ u i) →
    (∑ i, (v i - u i) < δ) →
    (∑ i, |f (v i) - f (u i)| < ε)

noncomputable def partialDeriv (n : ℕ) (g : (Fin n → ℝ) → ℝ) (i : Fin n) (y : Fin n → ℝ) : ℝ :=
  deriv (fun t => g (Function.update y i t)) (y i)

def hasPartialDeriv (n : ℕ) (g : (Fin n → ℝ) → ℝ) (i : Fin n) (y : Fin n → ℝ) : Prop :=
  ∃ p : ℝ, HasDerivAt (fun t => g (Function.update y i t)) p (y i)

def almostDifferentiable (n : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i : Fin n, ∀ᵐ y ∂MeasureTheory.volume,
    ∀ a b : ℝ, a ≤ b →
      AbsContOnSeg (fun t => g (Function.update y i t)) a b) ∧
  (∀ i : Fin n, ∀ᵐ y ∂MeasureTheory.volume,
    hasPartialDeriv n g i y) ∧
  (∀ i : Fin n,
    MeasureTheory.LocallyIntegrable (partialDeriv n g i) MeasureTheory.volume)

def claim_1 : Prop :=
  ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ),
    almostDifferentiable n g ↔
    (∀ i : Fin n, ∀ᵐ y ∂MeasureTheory.volume,
      ∀ a b : ℝ, a ≤ b →
        AbsContOnSeg (fun t => g (Function.update y i t)) a b) ∧
    (∀ i : Fin n, ∀ᵐ y ∂MeasureTheory.volume,
      hasPartialDeriv n g i y) ∧
    (∀ i : Fin n,
      MeasureTheory.LocallyIntegrable (partialDeriv n g i) MeasureTheory.volume)

end Audit.A3271s100
