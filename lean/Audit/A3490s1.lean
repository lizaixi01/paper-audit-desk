import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s1

def capSet {N : ℕ} (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∧ a = c

def claim_1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 0 < N → ∀ A : Finset (Fin N → ZMod 3), capSet A →
      (A.card : ℝ) / (3 : ℝ) ^ N ≤ C / (N : ℝ) ^ (1 + ε)

end Audit.A3490s1
