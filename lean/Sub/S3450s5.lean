import Mathlib
import Audit.A3450
import Audit.A3450s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s5

open Audit.A3450 Audit.A3450s5 Finset

private theorem product {k : ℕ} (j : Fin k) (v : Fin k → ℝ) :
    (∏ i, if i = j then 1 else v i) = ∏ i ∈ univ.erase j, v i := by
  rw [← filter_ne', prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : i = j <;> simp [h]

private theorem slice {X : Type} [DecidableEq X] {k : ℕ} (S : Finset (Fin k → X))
    (j : Fin k) (f g : X → ℝ) :
    claimJthConv S j (fun i x => if i < j then g x else f x) =
    conv S j (fun i => if i < j then g else f) := by
  funext x
  unfold claimJthConv conv avg
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [product j (fun i => if i < j then g (s i) else f (s i))]
  apply prod_congr rfl
  intro i _
  by_cases h : i < j <;> simp [h]

private theorem tuples {X : Type} {k : ℕ} (S : Finset (Fin k → X)) (f : X → ℝ) :
    claimTupleAvg S f = avg S (fun s => ∏ i, f (s i)) := by
  unfold claimTupleAvg avg claimTupleProd
  rw [div_eq_mul_inv, mul_comm]

private theorem ip {X : Type} [Fintype X] (f g : X → ℝ) :
    claimAvgInner f g = innerProd f g := by
  unfold claimAvgInner claimFinAvg innerProd
  rw [div_eq_mul_inv, mul_comm]

theorem solution : Audit.A3450.claim_5 ↔ Audit.A3450s5.claim_1 := by
  unfold Audit.A3450.claim_5 Audit.A3450s5.claim_1
  simp only [tuples, ip, slice]
  rfl

end Sub.S3450s5
