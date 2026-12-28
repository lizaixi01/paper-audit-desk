import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s26

open MeasureTheory
open scoped BigOperators

noncomputable def eNorm (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

noncomputable def c (d : ℕ) : ℝ :=
  Real.pi ^ ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def leb (d : ℕ) : MeasureTheory.Measure (Fin d → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin d => MeasureTheory.volume)

noncomputable def charFun (d : ℕ) (μ : MeasureTheory.Measure (Fin d → ℝ))
    (t : Fin d → ℝ) : ℂ :=
  ∫ x : Fin d → ℝ,
    Complex.exp (Complex.I * (((∑ i : Fin d, t i * (x i)) : ℝ) : ℂ)) ∂μ

noncomputable def devTerm (d n : ℕ)
    (μ : MeasureTheory.Measure (Fin d → ℝ))
    (z : Fin n → (Fin d → ℝ)) (k : Fin n) (t : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * (((∑ i : Fin d, t i * ((z k) i)) : ℝ) : ℂ)) -
    charFun d μ t

def claim_1 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
  ∀ (muX : MeasureTheory.Measure (Fin p → ℝ)),
  ∀ (muY : MeasureTheory.Measure (Fin q → ℝ)),
    MeasureTheory.IsProbabilityMeasure muX →
    MeasureTheory.IsProbabilityMeasure muY →
    MeasureTheory.Integrable (fun x : Fin p → ℝ => eNorm p x) muX →
    MeasureTheory.Integrable (fun y : Fin q → ℝ => eNorm q y) muY →
  ∀ (delta : ℝ), 0 < delta →
  ∀ (xk : Fin n → (Fin p → ℝ)) (yk : Fin n → (Fin q → ℝ)),
  ∀ k : Fin n,
    let tailT : Set (Fin p → ℝ) := {t | 1 / delta < eNorm p t}
    let Iu : ℝ := ∫ t in tailT,
      (‖devTerm p n muX xk k t‖ ^ 2) /
        (c p * (eNorm p t) ^ (1 + p)) ∂(leb p)
    let It : ℝ := ∫ t in tailT,
      (1 : ℝ) / (c p * (eNorm p t) ^ (1 + p)) ∂(leb p)
    let Jv : ℝ := ∫ s : Fin q → ℝ,
      (((1 : ℝ) / (n : ℝ)) * ∑ j : Fin n,
        ‖devTerm q n muY yk j s‖ ^ 2) /
        (c q * (eNorm q s) ^ (1 + q)) ∂(leb q)
    let R : ℝ := 16 * It * Jv
    let S : ℝ := (16 * delta) * ((2 : ℝ) / (n : ℝ)) *
      ∑ j : Fin n, (eNorm q (yk j) + (∫ y : Fin q → ℝ, eNorm q y ∂muY))
    Iu ≤ R ∧ R ≤ S

end Audit.A10234s26
