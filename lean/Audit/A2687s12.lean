import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s12

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x t c : ℝ, 1 ≤ x → 1 ≤ t → 1 ≤ c → c ≤ 10 →
    (Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x ∧
      c ≤ Finset.sum ((Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ p ∣ n ∧ Nat.ceil t ≤ p))
        (fun p => (1 : ℝ) / (p : ℝ))} : ℝ) ≤
      C * x * Real.exp (-(t ^ Real.exp (c - 1)))

end Audit.A2687s12
