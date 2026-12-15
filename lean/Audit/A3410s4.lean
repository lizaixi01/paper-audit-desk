import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3410s4

open MeasureTheory

noncomputable def radius {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

noncomputable def polarAngle {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) : ℝ :=
  Real.arccos (x ⟨0, by omega⟩ / radius x)

noncomputable def complexToCoordinates {d : ℕ} (hd : 2 ≤ d) (z : ℂ) : Fin d → ℝ :=
  fun i => if i = ⟨0, by omega⟩ then z.re
    else if i = ⟨1, by omega⟩ then z.im else 0

def claim_1 : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (f : (Fin d → ℝ) → ℝ),
    (∀ x y : Fin d → ℝ, radius x = radius y →
      polarAngle hd x = polarAngle hd y → f x = f y) →
    (↑(1 / Real.pi ^ ((d : ℝ) / 2) * ∫ x : Fin d → ℝ, f x) : ℂ) =
      1 / ((2 * Complex.I) ^ (d - 2) *
        (Real.sqrt Real.pi : ℂ) * (Real.Gamma (((d : ℝ) - 1) / 2) : ℂ)) *
      ∫ z : ℂ, (f (complexToCoordinates hd z) : ℂ) * (z - star z) ^ (d - 2)

end Audit.A3410s4
