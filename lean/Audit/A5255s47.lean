import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5255s47

-- The printed partition used in the ceiling discretisation on PDF p. 10.
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ x : ℝ, x ∈ Set.Icc 0 1 →
    x = 0 ∨
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 2 ∧
      x ∈ Set.Ioc (((k : ℝ) - 1) / n) ((k : ℝ) / n)) ∨
    x ∈ Set.Ioc (((n : ℝ) - 2) / n) (1 / ((n : ℝ) - 1)) ∨
    x ∈ Set.Ioc (((n : ℝ) - 1) / n) 1

end Audit.A5255s47
