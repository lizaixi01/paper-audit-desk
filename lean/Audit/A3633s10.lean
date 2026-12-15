import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s10

def AdjacentDb {U : Type*} {n : ℕ} (x y : Fin n → U) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def DifferExactly {U : Type*} {n : ℕ} (s : ℕ) (x y : Fin n → U) : Prop :=
  Set.ncard {i | x i ≠ y i} = s

def Sensitivity {U : Type*} {n : ℕ} (f : (Fin n → U) → ℝ) (Δf : ℝ) : Prop :=
  ∀ x y, AdjacentDb x y → |f x - f y| ≤ Δf

noncomputable def privacyLoss (P Q : MeasureTheory.Measure ℝ) (y : ℝ) : ℝ :=
  Real.log (P.rnDeriv Q y).toReal

noncomputable def SubGDiv (P Q : MeasureTheory.Measure ℝ) (μ τ : ℝ) : Prop :=
  (∫ y, privacyLoss P Q y ∂P) ≤ μ ∧
  MeasureTheory.Measure.support P = MeasureTheory.Measure.support Q ∧
  ∀ lam : ℝ, (∫ y, Real.exp (lam * (privacyLoss P Q y - ∫ z, privacyLoss P Q z ∂P)) ∂P) ≤ Real.exp (lam ^ 2 * τ ^ 2 / 2)

noncomputable def gaussianMechanism {U : Type*} {n : ℕ} (f : (Fin n → U) → ℝ) (σ : ℝ) (x : Fin n → U) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩

def claim_1 : Prop :=
  ∀ {U : Type*} {n : ℕ} (f : (Fin n → U) → ℝ) (Δf σ : ℝ), 0 < σ → Sensitivity f Δf →
    ∀ (s : ℕ) (x y : Fin n → U), DifferExactly s x y →
      SubGDiv (gaussianMechanism f σ x) (gaussianMechanism f σ y) (((s : ℝ) * Δf / σ) ^ 2 / 2) ((s : ℝ) * Δf)

end Audit.A3633s10
