import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s28

/-- Ratio inference in the proof of Theorem 1.4 (p. 7) of arXiv:2404.07500v3:
From r ≤ 1 / (p - 1) and r ≤ (2 + t) / (3 + t), infer 1 / (p - 1) ≥ (2 + t) / (3 + t). -/
def claim_1 : Prop :=
  ∀ (r : ℝ) (p t : ℕ),
    0 < r →
    Nat.Prime p →
    r ≤ 1 / ((p : ℝ) - 1) →
    r ≤ ((2 + t : ℕ) : ℝ) / ((3 + t : ℕ) : ℝ) →
    ((2 + t : ℕ) : ℝ) / ((3 + t : ℕ) : ℝ) ≤ 1 / ((p : ℝ) - 1)

end Audit.A4832s28
