import Mathlib
import Audit.A1944
import Audit.A1944s1

set_option autoImplicit false

namespace Sub.S1944s1

theorem solution : Audit.A1944.claim_1 ↔ Audit.A1944s1.claim_1 := by
  constructor
  · intro h
    exfalso
    have hx : ∀ i : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) i ∧ (fun _ => (1 : ℝ)) i ≤ 1 := by
      intro i
      constructor <;> norm_num
    have h1 := h 1 (fun _ => (1 : ℝ)) (by norm_num) hx
    simp [Audit.A1944.coordinateSum, Fin.sum_univ_one] at h1
  · intro h
    exfalso
    have hx : ∀ i : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) i ∧ (fun _ => (1 : ℝ)) i ≤ 1 := by
      intro i
      constructor <;> norm_num
    obtain ⟨z, hz, ⟨k, hk0, hk1, hkz⟩, hsqrt⟩ := h 1 (by norm_num) (fun _ => (1 : ℝ)) hx
    have hz0 := hz 0
    have hk0z := hkz 0
    simp [Fin.sum_univ_one] at hz0 hk0z
    have hkr : (k : ℝ) = 1 := by
      rw [← hk0z, hz0]
    have hki : k = 1 := by
      exact_mod_cast hkr
    rw [hki] at hk1
    norm_num at hk1

end Sub.S1944s1
