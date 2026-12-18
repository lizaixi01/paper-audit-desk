import Audit.A5313
import Audit.A5313s51

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5313s51

theorem row_agree (x y : Audit.A5313.U) :
    Audit.A5313.tb3_f3_raw x y = Audit.A5313s51.tableThreeRowThree x.val y.val := by
  unfold Audit.A5313.tb3_f3_raw Audit.A5313s51.tableThreeRowThree
  by_cases h : x.val ≤ (1/2 : ℝ)
  · rw [if_pos h, if_pos (show x.val ∈ Set.Icc 0 (1/2 : ℝ) from ⟨x.property.1,h⟩)]
  · rw [if_neg h, if_neg (fun hm => h hm.2)]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5313.claim_51 ↔ Audit.A5313s51.claim_1 := by
  unfold Audit.A5313.claim_51 Audit.A5313s51.claim_1
  constructor
  · intro h x y hx hy
    have hh := h ⟨x,hx⟩ ⟨y,hy⟩
    rw [row_agree] at hh
    exact hh
  · intro h x y
    rw [row_agree]
    exact h x.val y.val x.property y.property

end Sub.S5313s51
