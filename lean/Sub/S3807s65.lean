import Mathlib
import Audit.A3807
import Audit.A3807s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3807s65

theorem solution : Audit.A3807.claim_65 ↔ Audit.A3807s65.claim_1 := by
  have key : ∀ x : ZMod 2 × ZMod 2,
      Audit.A3807.gcPrintedTraceInverse x =
      ((Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega
          (Audit.A3807s65.gf4_trace
            (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega x))).1 +
        (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega_squared
          (Audit.A3807s65.gf4_trace
            (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega x))).1,
       (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega
          (Audit.A3807s65.gf4_trace
            (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega x))).2 +
        (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega_squared
          (Audit.A3807s65.gf4_trace
            (Audit.A3807s65.gf4_mul Audit.A3807s65.gf4_omega x))).2) := by
    decide
  constructor
  · intro h n u
    funext i
    have hk := key (u i)
    have h2 := h (u i)
    simp only [Audit.A3807s65.gf4Vector_add, Audit.A3807s65.gf4Vector_mul,
      Audit.A3807s65.gf4_trace_vector]
    exact hk.symm.trans h2
  · intro h u
    have hk := key u
    have hi := congrFun (h 1 (fun _ => u)) 0
    exact hk.trans hi

end Sub.S3807s65
