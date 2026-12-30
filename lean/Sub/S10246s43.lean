import Mathlib
import Audit.A10246
import Audit.A10246s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s43

open Audit.A10246 Audit.A10246s43

private theorem obj {a b x : ℝ} (hx : 0 < x) :
    dualObjective a b x = (recLinear a b x : EReal) := by
  rw [dualObjective,if_neg hx.ne']
  congr 1
  unfold recLinear
  ring

theorem solution : Audit.A10246.claim_43 ↔ Audit.A10246s43.claim_1 := by
  constructor
  · intro h a b ha hb
    obtain ⟨hp,he,hm⟩ := h a b ha hb
    refine ⟨hp.le,?_,by rw [obj hp,he]⟩
    intro x hx
    rcases hx.eq_or_lt with rfl|h'
    · simp [dualObjective]
    · rw [obj h',obj hp]
      exact EReal.coe_le_coe_iff.mpr (hm x h')
  · intro h a b ha hb
    obtain ⟨_,hm,he⟩ := h a b ha hb
    have hp : 0 < Real.sqrt (a/b) := by positivity
    rw [obj hp] at he
    refine ⟨hp,EReal.coe_injective he,?_⟩
    intro x hx
    have w := hm x hx.le
    rw [obj hx,obj hp] at w
    exact EReal.coe_le_coe_iff.mp w

end Sub.S10246s43
