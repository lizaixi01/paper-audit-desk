import Mathlib
import Audit.A1998
import Audit.A1998s3

set_option autoImplicit false

namespace Sub.S1998s3

theorem solution : Audit.A1998.claim_3 ↔ Audit.A1998s3.claim_1 := by
  have h3 : ¬ Audit.A1998.claim_3 := by
    unfold Audit.A1998.claim_3
    decide
  have h1 : ¬ Audit.A1998s3.claim_1 := by
    intro h
    have hj := h 3 (le_refl 3) (fun j => if j = 8 then Audit.A1998s3.eVec ⟨0, by omega⟩ else 0) (by simp) (by simp <;> norm_num)
    have hc := congrFun hj.1 ⟨0, by omega⟩
    simp [Audit.A1998s3.translateCode, Audit.A1998s3.eVec] at hc <;> exact absurd hc (by decide)
  constructor
  · intro hh
    exact absurd hh h3
  · intro hh
    exact absurd hh h1

end Sub.S1998s3
