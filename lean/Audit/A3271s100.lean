import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s100

noncomputable def AbsCont (h : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∀ x y : Fin k → ℝ,
    (∀ i, x i ≤ y i) →
    (∀ i j : Fin k, i < j → y i ≤ x j) →
    (∑ i, (y i - x i)) < δ →
    (∑ i, |h (y i) - h (x i)|) < ε

noncomputable def derivCoord {n : ℕ} (g : (Fin n → ℝ) → ℝ) (i : Fin n) (a : Fin n → ℝ) : ℝ :=
  deriv (fun t => g (Function.update a i t)) (a i)

noncomputable def AlmostDifferentiable {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ i : Fin n, ∀ᵐ a ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
    AbsCont (fun t => g (Function.update a i t))) ∧
  (∀ i : Fin n, ∀ᵐ a ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin n → ℝ)),
    DifferentiableAt ℝ (fun t => g (Function.update a i t)) (a i)) ∧
  (∀ i : Fin n, ∀ K : Set (Fin n → ℝ), IsCompact K →
    MeasureTheory.IntegrableOn (derivCoord g i) K MeasureTheory.volume)

noncomputable def WeaklyDifferentiable {n : ℕ} (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ f : Fin n → (Fin n → ℝ) → ℝ,
    (∀ i : Fin n, ∀ K : Set (Fin n → ℝ), IsCompact K →
      MeasureTheory.IntegrableOn (f i) K MeasureTheory.volume) ∧
    (∀ K : Set (Fin n → ℝ), IsCompact K →
      MeasureTheory.IntegrableOn g K MeasureTheory.volume) ∧
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
      ∀ i : Fin n,
        (∫ a, g a * deriv (fun t => φ (Function.update a i t)) (a i)
          ∂MeasureTheory.volume) =
        - ∫ a, f i a * φ a ∂MeasureTheory.volume

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ),
    AlmostDifferentiable g ↔ WeaklyDifferentiable g

end Audit.A3271s100
