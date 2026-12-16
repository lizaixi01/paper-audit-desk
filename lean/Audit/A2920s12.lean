import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s12

noncomputable def repCount (a₁ a₂ a₃ n : ℕ) : ℕ :=
  Nat.card { t : ℕ × ℕ × ℕ // a₁ * t.1 + a₂ * t.2.1 + a₃ * t.2.2 = n }

noncomputable def sylvesterOne (a₁ a₂ a₃ : ℕ) : ℕ :=
  Nat.card { n : ℕ // repCount a₁ a₂ a₃ n ≤ 1 }

def claim_1 : Prop :=
  (∀ i k : ℕ, 3 ≤ i → i + 2 ≤ k →
    (sylvesterOne (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) : ℚ) =
      1 / 2 * (3 * (Nat.fib i : ℚ) * (Nat.fib (i + 2) : ℚ) - (Nat.fib i : ℚ) -
        (Nat.fib (i + 2) : ℚ) + 1)) ∧
  (∀ i k : ℕ, 3 ≤ i → (k = i ∨ k = i + 1) →
    (sylvesterOne (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (2 * i + 1)) : ℚ) =
      1 / 2 * (3 * (Nat.fib i : ℚ) * (Nat.fib (i + 2) : ℚ) - (Nat.fib i : ℚ) -
        (Nat.fib (i + 2) : ℚ) + 1) -
        (2 * (Nat.fib i : ℚ) - (Nat.fib k : ℚ)) * (Nat.fib (k - 2) : ℚ)) ∧
  (∀ i k r : ℕ, 3 ≤ i → 3 ≤ k → k ≤ i - 1 →
    r = (Nat.fib i - 1) / Nat.fib k → 1 ≤ r →
    (sylvesterOne (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) : ℚ) =
      1 / 2 * (((Nat.fib i : ℚ) + 2 * (Nat.fib k : ℚ) - 1) *
        (Nat.fib (i + 2) : ℚ) - (Nat.fib i : ℚ) + 1) -
        ((r : ℚ) * (Nat.fib i : ℚ) -
          (((r : ℚ) - 1) * ((r : ℚ) + 2) / 2) * (Nat.fib k : ℚ)) *
          (Nat.fib (k - 2) : ℚ))

end Audit.A2920s12
