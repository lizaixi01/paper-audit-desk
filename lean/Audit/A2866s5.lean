import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s5

noncomputable def maxTerm (T : ℤ → ℝ) (p : ℤ) : ℝ :=
  sSup {x : ℝ | ∃ k : ℤ, k ≤ p ∧ x = (k : ℝ) * T (p - k)}

def claim_1 : Prop :=
  ∀ (T : ℤ → ℝ) (d e : ℝ), 0 < d → 0 < e →
    (∀ p : ℤ, (0 < p → T p ≤ maxTerm T p + d * (p : ℝ) ^ 2) ∧
      (p = 0 → T p ≤ e)) →
    (∀ p : ℤ, 0 < p → T p ≤ maxTerm T p + d * (p : ℝ) ^ 2) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun p : ℤ => maxTerm T p + d * (p : ℝ) ^ 2)
        (fun p : ℤ => (3 : ℝ) ^ ((p : ℝ) / 3))

end Audit.A2866s5
