import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s29

noncomputable def learningTimeAsDepthGrows
    (lam s u0 uf : ℝ) (N : ℕ) : ℝ :=
  ((1 / lam) / (N : ℝ)) *
    ((1 / (s ^ 2)) *
        Real.log ((uf * (u0 - s)) / (u0 * (uf - s))) +
      1 / (s * u0) - 1 / (s * uf))

def claim_1 : Prop :=
  ∀ (lam s u0 uf : ℝ),
    0 < lam →
    0 < s →
    0 < u0 →
    u0 < uf →
    uf < s →
    Filter.Tendsto
      (fun N : ℕ => learningTimeAsDepthGrows lam s u0 uf (N + 2))
      Filter.atTop (nhds 0)

end Audit.A10265s29
