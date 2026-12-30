import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s66

noncomputable def t_3 (c s u_0 u_f : ℝ) : ℝ :=
  c * Real.log (u_f * (s - u_0) / (u_0 * (s - u_f)))

noncomputable def t_inf (c s u_0 u_f : ℝ) : ℝ :=
  c * (Real.log (u_f * (u_0 - s) / (u_0 * (u_f - s))) + s / u_0 - s / u_f)

def claim_1 : Prop :=
  (∀ c s u_0 u_f : ℝ, 0 < c → 0 < s → 0 < u_0 → u_0 < u_f → u_f < s →
    t_inf c s u_0 u_f - t_3 c s u_0 u_f = c * s / u_0 - c * s / u_f) ∧
  (∀ c s : ℝ, 0 < c → 0 < s →
    Filter.Tendsto
      (fun eps : ℝ => (t_inf c s eps (s - eps) - t_3 c s eps (s - eps)) / (c * s / eps))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (1 : ℝ)))

end Audit.A10265s66
