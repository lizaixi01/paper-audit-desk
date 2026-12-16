import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s14

noncomputable def fib (n : ℕ) : ℕ := Nat.fib n

noncomputable def repCount (a b c n : ℕ) : ℕ :=
  (Finset.range (n / a + 1)).sum fun x =>
    (Finset.range (n / b + 1)).sum fun y =>
      ((Finset.range (n / c + 1)).filter fun z => a * x + b * y + c * z = n).card

noncomputable def sylvester (a b c p : ℕ) : ℚ :=
  (Nat.card {n : ℕ // repCount a b c n ≤ p} : ℚ)

def claim_1 : Prop :=
  ∀ i k : ℕ, 3 ≤ i → 3 ≤ k →
    let F := fun n : ℕ => (fib n : ℚ)
    let r : ℕ := (fib i - 1) / fib k
    let n3 := fun j : ℕ => sylvester (fib i) (fib (i + 2)) (fib (i + j)) 3
    (i + 3 ≤ k → n3 k = (1 / 2 : ℚ) * (7 * F i * F (i + 2) - F i - F (i + 2) + 1)) ∧
    (k = 2 * i + 2 → n3 k = (F i - 1) * F (i + 2) + F (2 * i + 2) - F i) ∧
    (k = 2 * i + 1 → n3 k = (F i + F (i - 2) - 1) * F (i + 2) + F (2 * i + 1) - F i) ∧
    (k = 2 * i → n3 k = (1 / 2 : ℚ) * ((5 * F i - 1) * F (i + 2) - F i + 1) - 2 * F i * F (i - 2)) ∧
    (k = 2 * i - 1 → 4 ≤ i →
      n3 k = (1 / 2 : ℚ) * ((F i + 4 * F (i - 1) - 1) * F (i + 2) - F i + 1) - 2 * F (i - 1) * F (i - 3)) ∧
    (k = 2 * i - 2 → 5 ≤ i →
      n3 k = (1 / 2 : ℚ) * ((3 * F i - 1) * F (i + 2) - F i + 1) - (8 * F i - 15 * F (i - 2)) * F (i - 4)) ∧
    (3 ≤ r → k ≤ i - 3 →
      n3 k = (1 / 2 : ℚ) * ((F i + 6 * F k - 1) * F (i + 2) - F i + 1) -
        (1 / 2 : ℚ) * (2 * (r : ℚ) * F i - ((r : ℚ) + 4) * ((r : ℚ) - 3) * F k) * F (k - 2))

end Audit.A2920s14
