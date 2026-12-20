import Audit.A5510
import Audit.A5510s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8670

open Audit.A5510 Audit.A5510s22

-- The two presentations differ in how they express the interval and the
-- decision procedure used for the piecewise exponential.
private theorem value25 (k : ℕ) (x : ℝ) : ex52_u k x = profile k x := by
  by_cases h : -(k : ℝ) ≤ x ∧ x ≤ 0
  · simp only [ex52_u, profile, Set.mem_Icc, ite_eq_left h]
  · simp only [ex52_u, profile, Set.mem_Icc, ite_eq_right h]

-- Transport the entire distance for arbitrary indices, without
-- assuming an order on them or any particular value of the supremum.
private theorem distance25 (m n : ℕ) :
    conv52_supDist (ex52_u m) (ex52_u n) =
      (⨆ x : ℝ, |profile m x - profile n x|) := by
  have h : (fun x : ℝ => |ex52_u m x - ex52_u n x|) =
      (fun x : ℝ => |profile m x - profile n x|) := by
    funext x
    rw [value25 m x, value25 n x]
  exact congrArg (fun f : ℝ → ℝ => ⨆ x, f x) h

theorem solution : Audit.A5510.claim_22 ↔ Audit.A5510s22.claim_1 := by
  constructor
  · intro original m n hn hnm
    exact (distance25 m n).symm.trans (original m n hn hnm)
  · intro second m n hn hnm
    exact (distance25 m n).trans (second m n hn hnm)

end Sub.S8670
