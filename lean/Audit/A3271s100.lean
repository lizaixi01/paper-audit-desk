import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s100

open MeasureTheory Filter Topology
open scoped Classical

abbrev EuclideanCoordinates (n : ℕ) := Fin n → ℝ

def coordinateLine {n : ℕ} (x : EuclideanCoordinates n) (i : Fin n) (s : ℝ) :
    EuclideanCoordinates n := x + fun j => s * (if i = j then 1 else 0)

noncomputable def directionalPartial {n : ℕ} (g : EuclideanCoordinates n → ℝ)
    (i : Fin n) (x : EuclideanCoordinates n) :=
  deriv (fun s => g (coordinateLine x i s)) 0

def almostDifferentiable {n : ℕ} (g : EuclideanCoordinates n → ℝ) : Prop :=
  ∀ i, (∀ᵐ x ∂(volume : Measure (EuclideanCoordinates n)), ∀ a b : ℝ,
      AbsolutelyContinuousOnInterval (fun s => g (coordinateLine x i s)) a b) ∧
    LocallyIntegrable (directionalPartial g i) volume

def weakDifferentiable {n : ℕ} (g : EuclideanCoordinates n → ℝ) : Prop :=
  LocallyIntegrable g volume ∧ ∀ i : Fin n, ∃ d : EuclideanCoordinates n → ℝ,
    LocallyIntegrable d volume ∧ ∀ φ : EuclideanCoordinates n → ℝ,
    ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      (∫ x, g x * directionalPartial φ i x ∂volume) = -(∫ x, d x * φ x ∂volume)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (g : EuclideanCoordinates n → ℝ), 0 < n →
    (weakDifferentiable g ↔ almostDifferentiable g)

end Audit.A3271s100
