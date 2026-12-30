import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11221s1

open MeasureTheory

def nextLaws (ε d : ℝ) {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet s →
    P.real s ≤ Real.exp ε * Q.real s + d ∧ Q.real s ≤ Real.exp ε * P.real s + d

def adaptiveView (ε d : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, p, q => 0 ≤ p ∧ p ≤ 1 ∧ q = p
  | k+1, p, q =>
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P Q : Measure Ω) (f g : Ω → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ nextLaws ε d P Q ∧
      Measurable f ∧ Measurable g ∧
      (∀ z, adaptiveView ε d k (f z) (g z)) ∧
      p = (∫ z, f z ∂P) ∧ q = (∫ z, g z ∂Q)

def claim_1 : Prop :=
  ∀ (ε δ δ' : ℝ) (k : ℕ), 0 ≤ ε → 0 ≤ δ → 0 ≤ δ' →
    0 < δ → 0 ≤ 2 * (k:ℝ) * Real.log (1/δ) →
    ∀ (R : Type) [MeasurableSpace R] (ρ : Measure R), IsProbabilityMeasure ρ →
    ∀ (p q : R → ℝ), Measurable p → Measurable q →
    (∀ r, adaptiveView ε δ' k (p r) (q r)) →
    (∫ r, p r ∂ρ) ≤ Real.exp (Real.sqrt (2 * (k:ℝ) * Real.log (1/δ)) * ε +
      (k:ℝ) * ε * (Real.exp ε - 1) / 2) * (∫ r, q r ∂ρ) + ((k:ℝ)*δ' + δ)

end Audit.A11221s1
