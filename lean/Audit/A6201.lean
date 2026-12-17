import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6201

open Filter
open scoped Topology

def indepSet {n : ℕ} (E : Finset (Finset (Fin n))) (Z : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ∃ x ∈ e, x ∉ Z

noncomputable def hyperAlpha (n : ℕ) (E : Finset (Finset (Fin n))) : ℕ := by
  classical
  exact ((Finset.univ.powerset).filter (fun Z => indepSet E Z)).sup (fun Z => Z.card)

def rDeg {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (E.filter (fun e => S ⊆ e)).card

noncomputable def rDegMax (n r : ℕ) (E : Finset (Finset (Fin n))) : ℕ :=
  (Finset.univ.powersetCard r).sup (fun S => rDeg E S)

def claim_1 : Prop :=
  ∃ c : ℕ → ℝ, (∀ k : ℕ, 0 < c k) ∧
    Tendsto (fun k => c k / ((k : ℝ) / Real.exp 1)) atTop (𝓝 1) ∧
    ∀ (r : ℕ), 2 ≤ r →
      ∀ (n : ℕ) (E : Finset (Finset (Fin n))),
        (∀ e ∈ E, e.card = r + 1) →
        (rDegMax n r E : ℝ) < (n : ℝ) / (Real.log (n : ℝ)) ^ (3 * r ^ 2) →
        c r * (((n : ℝ) / (rDegMax n r E : ℝ)) *
          Real.log ((n : ℝ) / (rDegMax n r E : ℝ))) ^ (1 / (r : ℝ)) ≤ (hyperAlpha n E : ℝ)

def claim_3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (m : ℕ) (U : Fin m → Ω → ℝ),
    (∀ i, MeasureTheory.Integrable (U i) μ) →
    (∀ i, MeasureTheory.MemLp (U i) 2 μ) →
    ProbabilityTheory.iIndepFun U μ →
    ∀ (b lam : ℝ), 0 < lam →
    (∀ i, ∀ᵐ ω ∂μ, U i ω ≤ (∫ ω, U i ω ∂μ) + b) →
    μ {ω | (∑ i, ∫ ω, U i ω ∂μ) + lam ≤ ∑ i, U i ω} ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2) /
        (2 * ProbabilityTheory.variance (∑ i, U i) μ + b * lam)))

end Audit.A6201
