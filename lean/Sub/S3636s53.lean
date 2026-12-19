import Mathlib
import Audit.A3636
import Audit.A3636s53

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s53

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3636.claim_53 ↔ Audit.A3636s53.claim_1 := by
  constructor
  · intro h53
    obtain ⟨h1, -⟩ := h53 Unit (fun _ => Fin 2)
      (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (by
        intro i
        refine ⟨?_, ?_, ?_⟩
        · intro x
          simp
        · intro x y
          simp
        · intro x y hh
          simp at hh)
      (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (1 : Fin 2))
    have hiff := h1 (fun _ : Unit => true)
    have hr : Audit.A3636.rdDiff (fun _ : Unit => (0 : Fin 2))
        (fun _ : Unit => (1 : Fin 2)) = (fun _ : Unit => true) := by
      funext i
      simp [Audit.A3636.rdDiff]
    have hl := hiff.mpr hr
    have hne := hl Unit.unit
    simp at hne
  · intro h1
    obtain ⟨hiff, -⟩ := h1 0 (fun _ _ _ => False) (fun _ => 0)
      (fun j => j + 1) (fun _ => 0)
      (by
        intro j hj
        cases Nat.not_lt_zero j hj)
      (by
        intro j hj _
        cases Nat.not_lt_zero j hj)
    have hadj := hiff.mpr (by
      intro j hj
      cases Nat.not_lt_zero j hj)
    have h01 := (hadj 0).1 rfl
    norm_num at h01

end Sub.S3636s53
