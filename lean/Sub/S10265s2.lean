import Mathlib
import Audit.A10265
import Audit.A10265s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s2

open Audit.A10265 Audit.A10265s2

theorem as_samples {n m p : ℕ} (h : ℕ) (X : Design n p) (Y : Design m p) :
    (fun W : Design h n × Design m h => dataLoss X Y W.1 W.2) =
    (fun W : Design h n × Design m h => trainingError n h m p X.col Y.col W.1 W.2) := by
  funext W
  unfold dataLoss errSq ips trainingError
  rw [Finset.sum_comm]
  simp only [Matrix.sub_apply, Matrix.mulVec_mulVec, pow_two]
  rfl

theorem nonzero_col {n p : ℕ} (X : Design n p) : X ≠ 0 ↔ ∃ j, X.col j ≠ 0 := by
  constructor
  · intro hx
    by_contra! h
    apply hx
    ext i j
    exact congrFun (h j) i
  · rintro ⟨j,hj⟩ h
    apply hj
    rw [h]
    rfl

theorem solution : Audit.A10265.claim_2 ↔ Audit.A10265s2.claim_1 := by
  constructor
  · intro first n h m p _ hh hm _ x y hx
    let X : Design n p := fun i j => x j i
    let Y : Design m p := fun i j => y j i
    have u := first n m h p X Y hh hm ((nonzero_col X).mpr hx)
    rw [as_samples] at u
    exact u
  · intro second n m h p X Y hh hm hX
    have hx := (nonzero_col X).mp hX
    obtain ⟨j,hj⟩ := hx
    have hn : 0 < n := by
      by_contra! hz
      apply hj
      funext i
      exact ((not_lt_of_ge hz) (Nat.zero_lt_of_lt i.isLt)).elim
    rw [as_samples]
    exact second n h m p hn hh hm (Nat.zero_lt_of_lt j.isLt) X.col Y.col ⟨j,hj⟩

end Sub.S10265s2
