import Mathlib
import Audit.A10265
import Audit.A10265s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s10

open Audit.A10265 Audit.A10265s10
open scoped Matrix

theorem mode_part {n h : ℕ} (s : Fin n → ℝ) (x : Fin h → ℝ)
    (y : Fin n → Fin h → ℝ) (α : Fin n) (j : Fin h) :
    (∑ β, y β j * ((if β = α then s α else 0) - modeDot x (y β))) =
    (s α - modeDot x (y α)) * y α j -
      ∑ β, if β = α then 0 else modeDot x (y β) * y β j := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ α)]
  have t : ∑ β, (if β = α then (0 : ℝ) else modeDot x (y β) * y β j) =
      ∑ β ∈ Finset.univ.erase α, modeDot x (y β) * y β j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ α), if_pos rfl, add_zero]
    refine Finset.sum_congr rfl fun β hb => ?_
    exact if_neg (Finset.mem_erase.mp hb).1
  rw [t, if_pos rfl, add_comm, mul_comm (y α j)]
  conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun β hb => ?_
  rw [if_neg (Finset.mem_erase.mp hb).1]
  ring

theorem left_velocity {n h : ℕ} (τ : ℝ) (s : Fin n → ℝ)
    (a b : Fin n → Fin h → ℝ) (α : Fin n) (j : Fin h) :
    modeVelocityA τ s a b α j =
    (1/τ) * leftF (Matrix.diagonal s) (Matrix.of a)ᵀ (Matrix.of b) j α := by
  have eq : leftF (Matrix.diagonal s) (Matrix.of a)ᵀ (Matrix.of b) j α =
      ∑ β, b β j * ((if β = α then s α else 0) - modeDot (a α) (b β)) := by
    simp only [leftF, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, modeDot]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h : β = α <;> simp [h, mul_comm]
  rw [eq,mode_part]
  simp [modeVelocityA, Finset.sum_apply, ite_apply, Pi.smul_apply]

theorem right_velocity {n h : ℕ} (τ : ℝ) (s : Fin n → ℝ)
    (a b : Fin n → Fin h → ℝ) (α : Fin n) (j : Fin h) :
    modeVelocityB τ s a b α j =
    (1/τ) * rightF (Matrix.diagonal s) (Matrix.of a)ᵀ (Matrix.of b) α j := by
  have h : (rightF (Matrix.diagonal s) (Matrix.of a)ᵀ (Matrix.of b))ᵀ =
      leftF (Matrix.diagonal s) (Matrix.of b)ᵀ (Matrix.of a) := by
    simp [rightF, leftF, Matrix.transpose_mul]
  have comm : modeDot (a α) (b α) = modeDot (b α) (a α) := by
    unfold modeDot
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [modeVelocityB, comm]
  change modeVelocityA τ s b a α j = _
  rw [left_velocity, ← h, Matrix.transpose_apply]

theorem fixed_point {n h : ℕ} (τ : ℝ) (ht : 0 < τ) (s : Fin n → ℝ)
    (a b : Fin n → Fin h → ℝ) :
    IsModeFixedPoint τ s a b ↔ atRest (Matrix.diagonal s) (Matrix.of a)ᵀ (Matrix.of b) := by
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · ext j α
      have h := congrFun (ha α) j
      rw [left_velocity] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    · ext α j
      have h := congrFun (hb α) j
      rw [right_velocity] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  · rintro ⟨ha, hb⟩
    constructor
    · intro α
      funext j
      rw [left_velocity, ha, Matrix.zero_apply, mul_zero]; rfl
    · intro α
      funext j
      rw [right_velocity, hb, Matrix.zero_apply, mul_zero]; rfl

theorem solution : Audit.A10265.claim_10 ↔ Audit.A10265s10.claim_1 := by
  constructor
  · intro first n h m _ hh _ τ ht s a b hs ho _ _ _ e α hz
    have t := first (max n m) h s (Matrix.of a)ᵀ (Matrix.of b) hh
      ⟨hs, fun _ _ h => ho _ _ h⟩ ((fixed_point τ ht s a b).mp e) α hz
    exact ⟨funext (fun j => (t j).1), funext (fun j => (t j).2)⟩
  · intro second n h s A B hh hs he α hα j
    have hn : 0 < n := Nat.zero_lt_of_lt α.isLt
    have c := second n h n hn hh hn 1 one_pos
    rw [max_self] at c
    let a : Fin n → Fin h → ℝ := fun i k => A k i
    let b : Fin n → Fin h → ℝ := fun i k => B i k
    have e := (fixed_point 1 one_pos s a b).mpr he
    have t := c s a b hs.1 (fun _ _ h => hs.2 h)
      (fun i hi => ((not_le.mpr i.isLt) (hi.elim id id)).elim)
      (fun i hi => ((not_le.mpr i.isLt) hi).elim)
      (fun i hi => ((not_le.mpr i.isLt) hi).elim) e α hα
    exact ⟨congrFun t.1 j, congrFun t.2 j⟩

end Sub.S10265s10
