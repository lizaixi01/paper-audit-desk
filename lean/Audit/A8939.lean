import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8939

noncomputable def T (k : ℕ) (x : ℝ) : ℝ :=
  max (x / 2) 0 - max (x - Real.rpow 2 (1 - 2 * (k : ℝ))) 0

noncomputable def R : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => T (k + 1) (R k x)

def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (x : ℝ), 0 ≤ x → x ≤ 1 →
    |x * (1 - x) - ∑ k ∈ Finset.range m, R (k + 1) x| ≤ Real.rpow 2 (-(m : ℝ))

end Audit.A8939
