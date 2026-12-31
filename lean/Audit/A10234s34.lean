import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s34

open MeasureTheory

noncomputable def c_d (d : ℕ) : ℝ :=
  Real.pi ^ ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def charJoint
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (t : EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  ∫ z, Complex.exp (Complex.I * (((inner ℝ t z.1 + inner ℝ s z.2 : ℝ) : ℂ))) ∂μ

noncomputable def charX
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (t : EuclideanSpace ℝ (Fin p)) : ℂ :=
  ∫ z, Complex.exp (Complex.I * ((inner ℝ t z.1 : ℝ) : ℂ)) ∂μ

noncomputable def charY
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  ∫ z, Complex.exp (Complex.I * ((inner ℝ s z.2 : ℝ) : ℂ)) ∂μ

noncomputable def dCovSq
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      (‖charJoint p q μ z.1 z.2 - charX p q μ z.1 * charY p q μ z.2‖ ^ (2 : ℕ)) /
        (c_d p * c_d q * ‖z.1‖ ^ (1 + (p : ℝ)) * ‖z.2‖ ^ (1 + (q : ℝ)))
    ∂((volume : Measure (EuclideanSpace ℝ (Fin p))).prod
      (volume : Measure (EuclideanSpace ℝ (Fin q))))

noncomputable def pairMeasure
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    Measure ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
             (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :=
  μ.prod μ

noncomputable def tripleMeasure
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    Measure (((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
              (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) ×
             (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :=
  (pairMeasure p q μ).prod μ

noncomputable def expX1X2Y1Y2
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℝ :=
  ∫ w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      ‖w.1.1 - w.2.1‖ * ‖w.1.2 - w.2.2‖
    ∂pairMeasure p q μ

noncomputable def expX1X2
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℝ :=
  ∫ w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      ‖w.1.1 - w.2.1‖
    ∂pairMeasure p q μ

noncomputable def expY1Y2
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℝ :=
  ∫ w : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      ‖w.1.2 - w.2.2‖
    ∂pairMeasure p q μ

noncomputable def expX1X2Y1Y3
    (p q : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℝ :=
  ∫ w : ((EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
         (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) ×
        (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)),
      ‖w.1.1.1 - w.1.2.1‖ * ‖w.1.1.2 - w.2.2‖
    ∂tripleMeasure p q μ

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))),
      IsProbabilityMeasure μ →
      Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) =>
        ‖z.1‖ ^ (2 : ℕ)) μ →
      Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) =>
        ‖z.2‖ ^ (2 : ℕ)) μ →
      Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) =>
        ‖z.1‖ * ‖z.2‖) μ ∧
      dCovSq p q μ =
        expX1X2Y1Y2 p q μ +
          expX1X2 p q μ * expY1Y2 p q μ -
          2 * expX1X2Y1Y3 p q μ

end Audit.A10234s34
