import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s100

open MeasureTheory
open scoped ContDiff

private noncomputable def partialAlong {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ)
    (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

private def lineRegular {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∀ i : Fin (n + 1),
    (∀ᵐ x : Fin n → ℝ ∂volume, ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun t => f (Fin.insertNth (α := fun _ => ℝ) i t x)) a b) ∧
    LocallyIntegrable (partialAlong f i) volume

private def weaklyDifferentiable {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
  ∀ i : Fin (n + 1), ∃ g : (Fin (n + 1) → ℝ) → ℝ,
    LocallyIntegrable g volume ∧
    ∀ φ : (Fin (n + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * partialAlong φ i x) = -(∫ x, g x * φ x)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ),
    lineRegular f ↔ weaklyDifferentiable f

end Audit.A4038s100
