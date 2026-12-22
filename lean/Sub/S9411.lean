import Mathlib
import Audit.A7865

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9411

open Audit.A7865

theorem refute_claim_22 : ¬ claim_22 := by
  intro h
  obtain ⟨a, d, _hd, ha, _hsum⟩ := h 2 0 (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) (fun x hx => (Nat.not_lt_zero x hx).elim) (by simp [win])
  exact Nat.not_lt_zero _ ha

end Sub.S9411
