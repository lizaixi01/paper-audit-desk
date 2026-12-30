import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s43

open Classical in
noncomputable def dualObjective (A B lam : ℝ) : EReal :=
  if lam = 0 then ⊥ else ((-((1 / 2 : ℝ) * (A / lam + B * lam)) : ℝ) : EReal)

def claim_1 : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B →
    let lam_star : ℝ := Real.sqrt (A / B)
    0 ≤ lam_star ∧
      (∀ lam : ℝ, 0 ≤ lam → dualObjective A B lam ≤ dualObjective A B lam_star) ∧
      dualObjective A B lam_star = ((-Real.sqrt (A * B) : ℝ) : EReal)

end Audit.A10246s43
