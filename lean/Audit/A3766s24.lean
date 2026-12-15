import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s24

open MeasureTheory

noncomputable def laplaceDensity (lam : ℝ) : ℝ → ℝ :=
  fun x => (1 / (2 * lam)) * Real.exp (-(|x|) / lam)

noncomputable def laplaceMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (laplaceDensity lam x))

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (δ : ℝ),
    0 < n → 0 < lam → 0 < δ →
    (Measure.pi (fun _ : Fin n => laplaceMeasure lam))
        {ω : Fin n → ℝ | |(∑ i, ω i) / n| ≥ δ}
      = ENNReal.ofReal (Real.exp (-(δ ^ 2 * n / (4 * lam ^ 2))))

end Audit.A3766s24
