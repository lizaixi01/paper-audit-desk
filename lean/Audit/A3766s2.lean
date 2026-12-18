import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s2

def neighboring {D : Type} {n : ℕ} (z z' : Fin n → D) : Prop :=
  ∃ i : Fin n, z i ≠ z' i ∧ ∀ j : Fin n, j ≠ i → z j = z' j

noncomputable def globalSensitivity {D : Type} {n : ℕ}
    (f : (Fin n → D) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ z z' : Fin n → D, neighboring z z' ∧ r = |f z - f z'| }

noncomputable def lapMeasure (lambda : ℝ) : MeasureTheory.Measure ℝ :=
  if lambda = 0 then
    MeasureTheory.Measure.dirac (0 : ℝ)
  else
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).withDensity
      (fun x : ℝ =>
        ENNReal.ofReal ((1 : ℝ) / (2 * lambda) *
          Real.exp (- |x| / lambda)))

noncomputable def laplaceMechanism {D : Type} {n : ℕ}
    (f : (Fin n → D) → ℝ) (eps : ℝ) (z : Fin n → D) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map
    (fun eta : ℝ => f z + eta)
    (lapMeasure (globalSensitivity f / eps))

noncomputable def differentiallyPrivate {D : Type} {n : ℕ}
    (eps : ℝ) (a : (Fin n → D) → MeasureTheory.Measure ℝ) : Prop :=
  ∀ (z z' : Fin n → D), neighboring z z' →
    ∀ S : Set ℝ,
      a z S ≤ ENNReal.ofReal (Real.exp eps) * a z' S

def claim_1 : Prop :=
  ∀ (n : ℕ) (D : Type) (f : (Fin n → D) → ℝ) (eps : ℝ),
    0 < eps →
      differentiallyPrivate eps
        (fun z : Fin n → D => laplaceMechanism f eps z)

end Audit.A3766s2
