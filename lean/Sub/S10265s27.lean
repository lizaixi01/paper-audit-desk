import Mathlib
import Audit.A10265
import Audit.A10265s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s27

open Audit.A10265 Audit.A10265s27 Filter Topology

theorem compare_fields (t s u : ℝ) (n : ℕ) :
    (field15 t (n+1) s u - field16 t (n+1) s u) / ((n+1:ℕ) : ℝ) =
    (((n:ℝ) * u ^ exponent n * (s-u) / (n+1:ℝ)) - u^2 * (s-u)) / t := by
  unfold field15 field16 field15Rhs field16Rhs exponent
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have nz : (n:ℝ)+1 ≠ 0 := by positivity
  change ((n:ℝ) * u ^ ((2:ℝ) - 2/n) * (s-u) / t - _ / t) / _ = _
  simp only [div_eq_mul_inv]
  field_simp

theorem solution : Audit.A10265.claim_27 ↔ Audit.A10265s27.claim_1 := by
  constructor
  · intro first t s u ht _ hu
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [compare_fields]
    have e := ((first s u hu).sub_const (u^2 * (s-u))).div_const t
    rw [sub_self, zero_div] at e
    exact e
  · intro second s u hu
    have z := (tendsto_add_atTop_iff_nat 1).mpr (second 1 0 u one_pos le_rfl hu)
    simp only [compare_fields, div_one] at z
    have a := (z.mul_const ((s-u)/(0-u))).add_const (u^2 * (s-u))
    rw [zero_mul, zero_add] at a
    apply a.congr'
    apply Eventually.of_forall
    intro i
    have hr : (0:ℝ)-u ≠ 0 := by linarith
    have hn : (i:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

end Sub.S10265s27
