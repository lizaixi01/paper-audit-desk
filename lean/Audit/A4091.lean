import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4091

open scoped BigOperators
open Finset

/- sub-linear convergence rate lemma (lemma:general, paper 1910.06378).
   Printed statement: eta_max >= 0, c >= 0, R >= 0, d non-negative, but the
   displayed right-hand side divides by eta_max and uses c1, c2 which are not
   declared (while c is unused).  We do not equate c with c1 or c2 and do not
   drop c: all three are kept as independent nonnegative parameters.
   Since d0/(eta_max*(R+1)) is undefined at eta_max = 0 (division by zero
   would be 0), we require 0 < eta_max; no eta_max = 0 disjunct is added.
   The step-size is a genuine positive step-size: 0 < eta <= eta_max. -/
def claim_2 : Prop :=
  ∀ (d : ℕ → ℝ), (∀ r, 0 ≤ d r) →
  ∀ (m c c₁ c₂ : ℝ) (R : ℕ), 0 < m → 0 ≤ c → 0 ≤ c₁ → 0 ≤ c₂ →
    ∃ η : ℝ, 0 < η ∧ η ≤ m ∧
      (1 / ((R : ℝ) + 1)) * (∑ r ∈ range (R + 1),
        (d r / η - d (r + 1) / η + c₁ * η + c₂ * η ^ 2)) ≤
      d 0 / (m * (R + 1)) + 2 * Real.sqrt (c₁ * d 0) / Real.sqrt (R + 1) +
      2 * (d 0 / (R + 1)) ^ ((2 : ℝ) / 3) * c₂ ^ ((1 : ℝ) / 3)

/- Counterexample: d identically zero, eta_max = 1, R = 1, c1 = c2 = 1.
   The left side equals eta + eta^2 > 0 for every positive eta <= 1, while
   every term on the right is zero, so no admissible step-size exists. -/
theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  have hh := h (fun _ => 0) (fun _ => le_rfl) 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh
  obtain ⟨t, ht, _, hbad⟩ := hh
  norm_num [sum_range_succ, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)] at hbad
  nlinarith [sq_nonneg t]

end Audit.A4091
