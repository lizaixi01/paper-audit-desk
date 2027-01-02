import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s65

noncomputable def learningTimeNL (N_l : ℕ) (c s u0 uf : ℝ) : ℝ :=
  let tau := c * ((N_l : ℝ) - 1) * s ^ ((2 * (N_l : ℝ) - 4) / ((N_l : ℝ) - 1))
  ∫ u in u0..uf, tau / (((N_l : ℝ) - 1) * u ^ (2 - 2 / ((N_l : ℝ) - 1)) * (s - u))

def claim_1 : Prop :=
  ∀ (c s u0 uf : ℝ),
    0 < c →
    0 < s →
    0 < u0 →
    u0 < uf →
    uf < s →
    let t3 := learningTimeNL 3 c s u0 uf
    t3 = c * Real.log (uf * (s - u0) / (u0 * (s - uf))) ∧
    ∃ tInf : ℝ,
      Filter.Tendsto (fun N_l : ℕ => learningTimeNL N_l c s u0 uf) Filter.atTop (nhds tInf) ∧
      tInf = c * (Real.log (uf * (u0 - s) / (u0 * (uf - s))) + s / u0 - s / uf)

end Audit.A10265s65
