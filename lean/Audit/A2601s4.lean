import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2601s4

def claim_1 : Prop :=
  let Psi : ℝ → Set ℕ := fun B => {b : ℕ | 0 < b ∧ (Nat.totient b : ℝ) ≤ B}
  let F : ℝ → Set ℚ := fun B =>
    {q : ℚ | ∃ a b : ℕ, b ∈ Psi B ∧ 1 ≤ a ∧ a ≤ b ∧ Nat.gcd a b = 1 ∧ q = (a : ℚ) / (b : ℚ)}
  ∃ B₀ : ℝ, ∀ B : ℝ, B₀ < B → ((F B).ncard : ℝ) ≤ B ^ 2

end Audit.A2601s4
