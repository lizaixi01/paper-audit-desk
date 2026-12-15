import Mathlib
import Audit.A2389
import Audit.A2389s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2389s1

theorem solution : Audit.A2389.claim_1 ↔ Audit.A2389s1.claim_1 := by
  have h_eq : (0.1 : ℝ) = 1/10 := by norm_num
  constructor
  · intro hA
    refine ⟨fun t => Real.sqrt (1 + t) - 1 - t / 2, ?_⟩
    intro t ht
    have h1 : (1 + t) ^ ((1 : ℝ) / 2) = Real.sqrt (1 + t) :=
      (Real.sqrt_eq_rpow (1 + t)).symm
    refine ⟨?_, ?_⟩
    · rw [h1]
      ring
    · rw [h1]
      exact hA t (h_eq ▸ ht)
  · intro hB
    obtain ⟨R, hR⟩ := hB
    intro t ht
    have ht' : |t| ≤ (0.1 : ℝ) := h_eq.symm ▸ ht
    obtain ⟨_, h2⟩ := hR t ht'
    have h1 : (1 + t) ^ ((1 : ℝ) / 2) = Real.sqrt (1 + t) :=
      (Real.sqrt_eq_rpow (1 + t)).symm
    rw [h1] at h2
    exact h2

end Sub.S2389s1
