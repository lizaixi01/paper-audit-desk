import Mathlib
import Audit.A2498
import Audit.A2498s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2498s18

theorem solution : Audit.A2498.claim_18 ↔ Audit.A2498s18.claim_1 := by
  unfold Audit.A2498.claim_18 Audit.A2498s18.claim_1
  refine forall_congr' fun m => forall_congr' fun k => forall_congr' fun i =>
    imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl ?_))))
  have hlloyd : Audit.A2498.lloyd 3 k i m = Audit.A2498s18.lloyd3 m k i := by
    unfold Audit.A2498.lloyd Audit.A2498.krawtchouk Audit.A2498s18.lloyd3
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg
      (fun x : ℤ => (-1 : ℤ) ^ j * x ^ (t - j) * (Nat.choose i j : ℤ) * (Nat.choose (m - i) (t - j) : ℤ))
      (by norm_num : ((3 : ℕ) : ℤ) - 1 = 2)
  rw [hlloyd]

end Sub.S2498s18
