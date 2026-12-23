import Mathlib
import Audit.A8991

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9467

open Audit.A8991

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  obtain ⟨Δ, hΔ1, hΔ2, hπ⟩ := h 1 1 (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
  let π : PathPolicy (1 / 1) :=
    ⟨fun _ _ _ => 1, fun _ _ _ => by norm_num, fun _ _ => by simp⟩
  have hreg : pathRegret 1 (pathMean 1 (1 / 1) Δ) π 1 = 0 := by
    unfold pathRegret
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro z _
    have hinner : (∑ t : Fin 1,
        (((1 : ℕ) : ℝ) * (∑ j : Fin (1 / 1), if j.val = 0 ∧ z t j then (1 : ℝ) else 0) -
          ((1 : ℕ) : ℝ) * (if z t (a t) then (1 : ℝ) else 0))) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have hat : a t = ⟨0, by norm_num⟩ := by
        apply Fin.ext
        have hlt := (a t).isLt
        simp only [] at hlt ⊢
        omega
      have hsum : (∑ j : Fin (1 / 1), if j.val = 0 ∧ z t j then (1 : ℝ) else 0) =
          (if z t (a t) then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
        · simp [hat]
        · intro j _ hj
          have hj0 : j = ⟨0, by norm_num⟩ := by
            apply Fin.ext
            have hlt := j.isLt
            simp only [] at hlt ⊢
            omega
          exact absurd hj0 hj
        · simp
      rw [hsum]
      simp
    rw [hinner, mul_zero]
  have hle := hπ π
  rw [hreg] at hle
  norm_num at hle

end Sub.S9467
