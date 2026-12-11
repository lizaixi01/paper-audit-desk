import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Audit.A2228

def claim_1 : Prop := ∃ v : ℝ, 0≤v ∧ (0:ℝ)*v=1

theorem refute_claim_1 : ¬ claim_1 := by
  rintro ⟨v,_,hv⟩
  simp at hv

end Audit.A2228
