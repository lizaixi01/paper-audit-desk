import Mathlib
import Audit.A3835
import Audit.A3835s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3835s33

open SimpleGraph

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3835.claim_33 ↔ Audit.A3835s33.claim_1 := by
  unfold Audit.A3835.claim_33 Audit.A3835s33.claim_1 Audit.A3835.exceptional
  constructor
  · intro first V _ _ _ G _ hn k hk ⟨u, hu, hrest⟩
    have h := first V G hn u k hk ⟨hu, hrest⟩
    dsimp only at h ⊢
    rw [one_div_mul_eq_div, one_div_mul_eq_div] at h
    exact h
  · intro second V _ _ _ G _ hn u k hk ⟨hu, hrest⟩
    dsimp only
    rw [one_div_mul_eq_div, one_div_mul_eq_div]
    exact second V G hn k hk ⟨u, hu, hrest⟩

end Sub.S3835s33
