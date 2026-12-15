import Mathlib
import Audit.A2532
import Audit.A2532s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2532s1

theorem solution : Audit.A2532.claim_1 ↔ Audit.A2532s1.claim_1 := by
  constructor
  · intro h
    have h10 : (1 : ℝ) = 0 := by
      simpa using (h 0 0 0).1
    have key : ∀ u v : ℝ, u = v := by
      intro u v
      calc
        u = 1 * u := by simp
        _ = 0 * u := by rw [h10]
        _ = 0 := by simp
        _ = 0 * v := by simp
        _ = 1 * v := by rw [h10]
        _ = v := by simp
    intro a k n
    exact ⟨key _ _, key _ _⟩
  · intro h
    have h10 : (1 : ℝ) = 0 := by
      simpa using (h 0 0 0).1
    have key : ∀ u v : ℝ, u = v := by
      intro u v
      calc
        u = 1 * u := by simp
        _ = 0 * u := by rw [h10]
        _ = 0 := by simp
        _ = 0 * v := by simp
        _ = 1 * v := by rw [h10]
        _ = v := by simp
    intro a k n
    exact ⟨key _ _, key _ _⟩

end Sub.S2532s1
