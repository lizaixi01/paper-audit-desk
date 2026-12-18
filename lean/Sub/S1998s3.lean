import Audit.A1998
import Audit.A1998s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1998s3

theorem pair_readback (a b : ℕ × ℕ) : [a.1, a.2] = [b.1, b.2] ↔ a = b := by
  constructor
  · intro h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1
  · intro h
    exact congrArg (fun w : ℕ × ℕ => [w.1, w.2]) h

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1998.claim_3 ↔ Audit.A1998s3.claim_1 := by
  change ([0, 2] = [2, 0] ∧ [1, 2] = [0, 0]) ↔
    (((0, 2) : ℕ × ℕ) = (2, 0) ∧ ((1, 2) : ℕ × ℕ) = (0, 0))
  exact and_congr (pair_readback (0, 2) (2, 0)) (pair_readback (1, 2) (0, 0))

end Sub.S1998s3
