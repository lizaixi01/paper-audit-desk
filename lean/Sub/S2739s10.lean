import Mathlib
import Audit.A2739
import Audit.A2739s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s10

open MeasureTheory RCLike
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal BigOperators MeasureTheory

theorem solution : Audit.A2739.claim_10 ↔ Audit.A2739s10.claim_1 := by
  constructor
  · intro h K _ Ω _ μ ρ hρ hρ0 hρ1 a A f g hf hg hf2 hg2 hcross hcond
    simpa [Audit.A2739.auditCond, Audit.A2739.auditNormSq,
      Audit.A2739.auditCross, Audit.A2739.auditNumericBounds, Pi.smul_apply,
      smul_eq_mul] using h K Ω μ a A f g hf hg
  · intro h K _ Ω _ μ a A f g hf hg
    have hf2 : Integrable (fun s => ‖f s‖ ^ 2) μ :=
      hf.integrable_norm_pow (by norm_num)
    have hg2 : Integrable (fun s => ‖g s‖ ^ 2) μ :=
      hg.integrable_norm_pow (by norm_num)
    have hcross : Integrable (fun s => f s * star (g s)) μ := by
      change Integrable (f * star g) μ
      exact hf.integrable_mul hg.star
    have hu : MemLp (fun s => A * g s - f s) 2 μ :=
      (hg.const_mul A).sub hf
    have hv : MemLp (fun s => star (f s) - star a * star (g s)) 2 μ :=
      hf.star.sub ((hg.star).const_mul (star a))
    have hcond : Integrable
        (fun s => RCLike.re ((A * g s - f s) *
          (star (f s) - star a * star (g s)))) μ := by
      have hp := hu.integrable_mul hv
      change Integrable (fun s => RCLike.re
        ((fun s => A * g s - f s) s * (fun s => star (f s) -
          star a * star (g s)) s)) μ
      exact hp.re
    have hmain := h K Ω μ (fun _ => (1 : ℝ)) measurable_const
      (by intro s; norm_num) (by intro s; rfl) a A f g hf hg hf2 hg2 hcross hcond
    simpa [Audit.A2739.auditCond, Audit.A2739.auditNormSq,
      Audit.A2739.auditCross, Audit.A2739.auditNumericBounds, Pi.smul_apply,
      smul_eq_mul] using hmain

end Sub.S2739s10
