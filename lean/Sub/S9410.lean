import Mathlib
import Audit.A3807

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9410

open Audit.A3807

theorem refute_claim_18 : ¬ claim_18 := by
  intro h
  have hsd : gbSelfDual ({0} : gbWords 0) := by
    constructor
    · constructor
      · simp
      · intro u hu v hv
        simp only [Finset.mem_singleton] at hu hv
        rw [hu, hv]
        simp
    · ext w
      simp only [Finset.mem_singleton]
      rw [gbMemDual]
      constructor
      · intro _
        exact Subsingleton.elim w 0
      · intro hw v hv
        simp only [Finset.mem_singleton] at hv
        rw [hw, hv]
        simp [gbDot]
  have hdiv : ∀ w ∈ ({0} : gbWords 0), (3 : ℤ) ∣ (gbWeight w : ℤ) := by
    intro w hw
    simp only [Finset.mem_singleton] at hw
    rw [hw]
    simp [gbWeight]
  have h32 := h 0 {0} 3 hsd (by norm_num) hdiv
  norm_num at h32

end Sub.S9410
