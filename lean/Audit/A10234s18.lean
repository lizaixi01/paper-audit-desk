import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s18

open MeasureTheory

abbrev Vec (p : ℕ) := Fin p → ℝ

noncomputable def eInner (p : ℕ) (x y : Vec p) : ℝ :=
  Finset.univ.sum (fun i : Fin p => x i * y i)

noncomputable def eNorm (p : ℕ) (x : Vec p) : ℝ :=
  Real.sqrt (Finset.univ.sum (fun i : Fin p => (x i) ^ 2))

noncomputable def c (d : ℕ) : ℝ :=
  Real.rpow Real.pi ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def lebesgue (p : ℕ) : Measure (Vec p) :=
  Measure.pi (fun _ : Fin p => (volume : Measure ℝ))

noncomputable def charX {p q : ℕ} (μ : Measure (Vec p × Vec q)) (t : Vec p) : ℂ :=
  ∫ z : Vec p × Vec q, Complex.exp (Complex.I * ((eInner p t z.1 : ℝ) : ℂ)) ∂μ

noncomputable def charY {p q : ℕ} (μ : Measure (Vec p × Vec q)) (s : Vec q) : ℂ :=
  ∫ z : Vec p × Vec q, Complex.exp (Complex.I * ((eInner q s z.2 : ℝ) : ℂ)) ∂μ

noncomputable def charJoint {p q : ℕ} (μ : Measure (Vec p × Vec q))
    (t : Vec p) (s : Vec q) : ℂ :=
  ∫ z : Vec p × Vec q,
    Complex.exp (Complex.I * ((eInner p t z.1 + eInner q s z.2 : ℝ) : ℂ)) ∂μ

noncomputable def margX {p q : ℕ} (μ : Measure (Vec p × Vec q)) : Measure (Vec p) :=
  Measure.map (fun z : Vec p × Vec q => z.1) μ

noncomputable def margY {p q : ℕ} (μ : Measure (Vec p × Vec q)) : Measure (Vec q) :=
  Measure.map (fun z : Vec p × Vec q => z.2) μ

noncomputable def weightJoint (p q : ℕ) (t : Vec p) (s : Vec q) :=
  (ENNReal.ofReal (c p * c q * eNorm p t ^ (1 + p) * eNorm q s ^ (1 + q)))⁻¹

noncomputable def weightX (p : ℕ) (t : Vec p) :=
  (ENNReal.ofReal (c p * eNorm p t ^ (1 + p)))⁻¹

noncomputable def weightY (q : ℕ) (s : Vec q) :=
  (ENNReal.ofReal (c q * eNorm q s ^ (1 + q)))⁻¹

noncomputable def jointIntegral {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ z : Vec p × Vec q,
    ENNReal.ofReal (‖charJoint μ z.1 z.2 - charX μ z.1 * charY μ z.2‖ ^ 2)
      * weightJoint p q z.1 z.2
    ∂(Measure.prod (lebesgue p) (lebesgue q))

noncomputable def marginalIntegralX {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ t : Vec p,
    ENNReal.ofReal (1 - ‖charX μ t‖ ^ 2) * weightX p t ∂(lebesgue p)

noncomputable def marginalIntegralY {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ s : Vec q,
    ENNReal.ofReal (1 - ‖charY μ s‖ ^ 2) * weightY q s ∂(lebesgue q)

noncomputable def productBound {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  marginalIntegralX μ * marginalIntegralY μ

noncomputable def cosKernelX (p : ℕ) (xx : Vec p × Vec p) :=
  ∫⁻ t : Vec p,
    ENNReal.ofReal (1 - Real.cos (eInner p t (xx.1 - xx.2))) * weightX p t
    ∂(lebesgue p)

noncomputable def cosExpectationX {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ xx : Vec p × Vec p, cosKernelX p xx
    ∂(Measure.prod (margX μ) (margX μ))

noncomputable def cosKernelY (q : ℕ) (yy : Vec q × Vec q) :=
  ∫⁻ s : Vec q,
    ENNReal.ofReal (1 - Real.cos (eInner q s (yy.1 - yy.2))) * weightY q s
    ∂(lebesgue q)

noncomputable def cosExpectationY {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ yy : Vec q × Vec q, cosKernelY q yy
    ∂(Measure.prod (margY μ) (margY μ))

noncomputable def cosBound {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  cosExpectationX μ * cosExpectationY μ

noncomputable def normExpectationX {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ xx : Vec p × Vec p, ENNReal.ofReal (eNorm p (xx.1 - xx.2))
    ∂(Measure.prod (margX μ) (margX μ))

noncomputable def normExpectationY {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ yy : Vec q × Vec q, ENNReal.ofReal (eNorm q (yy.1 - yy.2))
    ∂(Measure.prod (margY μ) (margY μ))

noncomputable def normBound {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  normExpectationX μ * normExpectationY μ

noncomputable def firstMoment {p q : ℕ} (μ : Measure (Vec p × Vec q)) :=
  ∫⁻ z : Vec p × Vec q,
    ENNReal.ofReal (eNorm p z.1 + eNorm q z.2) ∂μ

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (μ : Measure (Vec p × Vec q)), IsProbabilityMeasure μ →
      firstMoment μ < ⊤ →
        jointIntegral μ ≤ productBound μ ∧
        productBound μ = cosBound μ ∧
        cosBound μ = normBound μ ∧
        normBound μ < ⊤

end Audit.A10234s18
