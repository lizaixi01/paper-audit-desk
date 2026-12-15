import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s3

open MeasureTheory

abbrev V := EuclideanSpace ℝ (Fin 8)

noncomputable def unitV : V := EuclideanSpace.single 0 1

noncomputable def zvec (z : ℂ) : V :=
  EuclideanSpace.single 0 z.re + EuclideanSpace.single 1 z.im

noncomputable def fz3 (z : ℂ) : ℝ :=
  (1 / Real.pi ^ 4) *
    ∫ (x : V), 1 / (‖x‖ ^ 6 * ‖x - unitV‖ ^ 6 * ‖x - zvec z‖ ^ 6) ∂(volume)

noncomputable def claim_1 : Prop :=
  ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
    (fz3 z : ℂ) =
      (2 * z * (starRingEnd ℂ) z - z - (starRingEnd ℂ) z + 2) /
        (2 * (z * (starRingEnd ℂ) z * (z - 1) * ((starRingEnd ℂ) z - 1)) ^ 2)

end Audit.A3410s3
