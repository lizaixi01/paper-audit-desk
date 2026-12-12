import Mathlib
import Audit.A1937

set_option autoImplicit false

namespace Sub.S1937h3

theorem solution : ¬ Audit.A1937.claim_3 := by
  intro h
  have h1 := h 1 (by norm_num)
  obtain ⟨N, hN⟩ := h1 2 (by norm_num)
  have h3 := hN (N + 1) (by omega)
  have hL : Audit.A1937.leftIndex 1 (N + 1) = 1 := by
    show (1 : Nat) ^ (N + 1) = 1
    exact one_pow _
  have hR : Audit.A1937.rightIndex 1 (N + 1) = N + 2 := by
    show (1 : Nat) ^ (N + 1) + (N + 1) = N + 2
    rw [one_pow]
    omega
  rw [hL, hR] at h3
  omega

end Sub.S1937h3
