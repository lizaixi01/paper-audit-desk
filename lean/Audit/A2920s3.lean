import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s3

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def repCount (a b c : ℕ) (n : ℤ) : ℕ :=
  (((Finset.Icc 0 n.toNat).product ((Finset.Icc 0 n.toNat).product
    (Finset.Icc 0 n.toNat))).filter fun t =>
      (t.1 : ℤ) * a + (t.2.1 : ℤ) * b + (t.2.2 : ℤ) * c = n).card

noncomputable def g (p : ℕ) (a b c : ℕ) : ℤ :=
  sSup {n : ℤ | 0 ≤ n ∧ repCount a b c n ≤ p}

def claim_1 : Prop :=
  ∀ i k : ℕ, 3 ≤ i →
    (((k ≥ i + 2) →
      g 1 (fib i) (fib (i + 2)) (fib (i + k)) =
        ((2 * fib i : ℕ) - 1 : ℕ) * fib (i + 2) - fib i) ∧
    ((k = 2 * i + 1) →
      g 1 (fib i) (fib (i + 2)) (fib (i + k)) =
        (((fib (i - 2) : ℕ) - 1 : ℕ) * fib (i + 2) + fib (2 * i + 1) - fib i)) ∧
    ((k = 2 * i) →
      g 1 (fib i) (fib (i + 2)) (fib (i + k)) =
        (((fib i : ℕ) - 1 : ℕ) * fib (i + 2) + fib (2 * i) - fib i)) ∧
    (((fib i - 1) / fib k ≥ 1) →
      g 1 (fib i) (fib (i + 2)) (fib (i + k)) =
        if ((fib i : ℤ) - ((fib i - 1) / fib k : ℕ) * fib k) * fib (i + 2) ≥
            (fib (k - 2) : ℤ) * fib i then
          (((fib i : ℤ) - ((fib i - 1) / fib k : ℕ) * fib k - 1) * fib (i + 2) +
            (((fib i - 1) / fib k : ℕ) + 1 : ℕ) * fib (i + k) - fib i)
        else
          (((fib k : ℕ) - 1 : ℕ) * fib (i + 2) +
            ((fib i - 1) / fib k : ℕ) * fib (i + k) - fib i)))

end Audit.A2920s3
