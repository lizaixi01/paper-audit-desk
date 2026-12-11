import Mathlib
import Audit.A1752

set_option autoImplicit false

namespace Sub.S1752h1

theorem solution : ¬ Audit.A1752.claim_1 := by
  intro h
  obtain ⟨s, _, hs⟩ := h (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun k => by simp)
  have h0 := (hs 0).1
  have hp : Audit.A1752.productThrough (fun _ => (0 : ℝ)) 0 = 0 := by
    simp [Audit.A1752.productThrough]
  rw [hp] at h0
  simp at h0

end Sub.S1752h1
