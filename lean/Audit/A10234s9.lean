import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s9

open MeasureTheory Filter
open scoped Classical BigOperators

abbrev E (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

noncomputable def cConst (d : ℕ) : ℝ :=
  Real.pi ^ ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def charFunR {p : ℕ} (μ : Measure (E p)) (t : E p) : ℂ :=
  ∫ x : E p, Complex.exp (Complex.I * (inner ℝ t x : ℂ)) ∂μ

noncomputable def margFst {p q : ℕ} (π : Measure (E p × E q)) : Measure (E p) :=
  Measure.map (fun z : E p × E q => z.1) π

noncomputable def margSnd {p q : ℕ} (π : Measure (E p × E q)) : Measure (E q) :=
  Measure.map (fun z : E p × E q => z.2) π

noncomputable def charFunJoint {p q : ℕ} (π : Measure (E p × E q))
    (t : E p) (s : E q) : ℂ :=
  ∫ z : E p × E q,
    Complex.exp (Complex.I * ((inner ℝ t z.1 + inner ℝ s z.2 : ℝ) : ℂ)) ∂π

noncomputable def dCovSq {p q : ℕ} (π : Measure (E p × E q)) : ℝ :=
  (1 / (cConst p * cConst q)) *
    ∫ t : E p,
      (∫ s : E q,
        (‖charFunJoint π t s - charFunR (margFst π) t * charFunR (margSnd π) s‖ ^ 2) /
          (Real.rpow (‖t‖) (1 + (p : ℝ)) * Real.rpow (‖s‖) (1 + (q : ℝ)))
        ∂volume) ∂volume

noncomputable def dCov {p q : ℕ} (π : Measure (E p × E q)) : ℝ :=
  Real.sqrt (dCovSq π)

noncomputable def distRow {m n : ℕ} (z : Fin n → E m) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, ‖z k - z l‖

noncomputable def distCol {m n : ℕ} (z : Fin n → E m) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, ‖z k - z l‖

noncomputable def distGrand {m n : ℕ} (z : Fin n → E m) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * ∑ k : Fin n, ∑ l : Fin n, ‖z k - z l‖

noncomputable def centeredDist {m n : ℕ} (z : Fin n → E m) (k l : Fin n) : ℝ :=
  ‖z k - z l‖ - distRow z k - distCol z l + distGrand z

noncomputable def empDCovSq {p q n : ℕ} (x : Fin n → E p) (y : Fin n → E q) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ k : Fin n, ∑ l : Fin n, centeredDist x k l * centeredDist y k l

noncomputable def empS2 {p q n : ℕ} (x : Fin n → E p) (y : Fin n → E q) : ℝ :=
  ((1 / ((n : ℝ) ^ 2)) * ∑ k : Fin n, ∑ l : Fin n, ‖x k - x l‖) *
    ((1 / ((n : ℝ) ^ 2)) * ∑ k : Fin n, ∑ l : Fin n, ‖y k - y l‖)

noncomputable def normalDensity (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

noncomputable def normalCDF (x : ℝ) : ℝ :=
  ∫ t : ℝ, (if t ≤ x then normalDensity t else 0) ∂volume

noncomputable def normalQuantile (u : ℝ) : ℝ :=
  sInf { x : ℝ | u ≤ normalCDF x }

noncomputable def testRejects (n : ℕ) (α : ℝ) {p q : ℕ}
    (x : Fin n → E p) (y : Fin n → E q) : Prop :=
  ((n : ℝ) * empDCovSq x y / empS2 x y) > (normalQuantile (1 - α / 2)) ^ 2

noncomputable def sampleLaw {m : ℕ} (μ : Measure (E m)) (n : ℕ) :
    Measure (Fin n → E m) :=
  Measure.pi (fun _ : Fin n => μ)

noncomputable def achievedSignificance {p q : ℕ} (n : ℕ) (α : ℝ)
    (μ : Measure (E p)) (ν : Measure (E q)) : ℝ :=
  ((Measure.prod (sampleLaw μ n) (sampleLaw ν n))
    { z : (Fin n → E p) × (Fin n → E q) | testRejects n α z.1 z.2 }).toReal

noncomputable def FiniteFirstMoment {p q : ℕ} (π : Measure (E p × E q)) : Prop :=
  Integrable (fun z : E p × E q => ‖z.1‖ + ‖z.2‖) π

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (α : ℝ), 0 < α → α ≤ (0.215 : ℝ) →
      (∀ (π : Measure (E p × E q)),
          IsProbabilityMeasure π →
          FiniteFirstMoment π →
            ∃ L : ℝ,
              Filter.Tendsto
                (fun n : ℕ => achievedSignificance n α (margFst π) (margSnd π))
                Filter.atTop (nhds L) ∧ L ≤ α) ∧
      sSup
        { L : ℝ |
          ∃ π : Measure (E p × E q),
            IsProbabilityMeasure π ∧
            FiniteFirstMoment π ∧
            dCov π = 0 ∧
            Filter.Tendsto
              (fun n : ℕ => achievedSignificance n α (margFst π) (margSnd π))
              Filter.atTop (nhds L) } = α

end Audit.A10234s9
