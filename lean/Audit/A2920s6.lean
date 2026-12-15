import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s6

def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def representations (a b c n : ℕ) : ℕ :=
  (((Finset.range (n + 1)).product
    ((Finset.range (n + 1)).product (Finset.range (n + 1)))).filter
    (fun xyz => a * xyz.1 + b * xyz.2.1 + c * xyz.2.2 = n)).card

def pFrobenius (a b c p : ℕ) : ℕ :=
  ((Finset.range ((p + 1) * a * b * c + 1)).filter
    (fun n => representations a b c n ≤ p)).sup id

def claim_1 : Prop :=
  ∀ (i k p r : ℕ),
    i ≥ 3 → k ≥ 3 →
    r = (fib i - 1) / fib k →
    r ≥ p → ¬ (r = 0 ∧ p = 0) →
    (pFrobenius (fib i) (fib (i + 2)) (fib (i + k)) p : ℤ) =
      if ((fib i : ℤ) - (r : ℤ) * (fib k : ℤ)) * (fib (i + 2) : ℤ) ≥
          (fib (k - 2) : ℤ) * (fib i : ℤ) then
        ((fib i : ℤ) - (r : ℤ) * (fib k : ℤ) - 1) * (fib (i + 2) : ℤ) +
          ((r : ℤ) + (p : ℤ)) * (fib (i + k) : ℤ) - (fib i : ℤ)
      else
        ((fib k : ℤ) - 1) * (fib (i + 2) : ℤ) +
          ((r : ℤ) + (p : ℤ) - 1) * (fib (i + k) : ℤ) - (fib i : ℤ)

end Audit.A2920s6
