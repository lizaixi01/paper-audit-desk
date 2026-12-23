import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9398

open Audit.A3722

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  have h5 := (h 1 (le_refl 1)).2.2.2.2.1
  have hd5 : s5_d5 1 = 653 := by
    norm_num [s5_d5, s5_d4, s5_d3, s5_d2, s5_d1]
  rw [hd5] at h5
  have hmem : 411 ∈ cycCoset 2 (2 ^ (8 * 1 + 4) + 1) 653 := by
    apply Finset.mem_image.mpr
    exact ⟨5, Finset.mem_range.mpr (by norm_num), by norm_num⟩
  have hle := h5.2 411 hmem
  norm_num at hle

end Sub.S9398
