import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Audit.A1935

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4120

open Audit.A1935

theorem prove_claim_1 : Audit.A1935.claim_1 := by
  intro n w x a p p₁ p₂ ha hp hw hsum hfirst hsecond
  have slope : occupancySlope a p p₁ p₂ =
      (moment w x 2 - (moment w x 1)^2) / a := by
    rw [occupancySlope, hfirst, hsecond]
    field_simp
    ring
  refine ⟨slope, ?_⟩
  rw [slope]
  apply div_nonneg _ ha.le
  let m := moment w x 1
  calc
    0 ≤ ∑ i, w i * (x i - m)^2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    _ = ∑ i, (w i * (x i)^2 - w i * (x i)^1 * (2*m) + w i * m^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = moment w x 2 - moment w x 1 * (2*m) + (∑ i, w i) * m^2 := by
      simp only [moment, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = moment w x 2 - (moment w x 1)^2 := by
      rw [hsum]
      dsimp [m]
      ring

end Sub.S4120
