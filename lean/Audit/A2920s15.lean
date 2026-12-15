import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s15

noncomputable def repCount (a b c n : ℕ) : ℕ :=
  Nat.card {t : ℕ × ℕ × ℕ // a * t.1 + b * t.2.1 + c * t.2.2 = n}

noncomputable def pSylvester (a b c p : ℕ) : ℕ :=
  Nat.card {n : ℕ // repCount a b c n ≤ p}

def fibR (n : ℕ) : ℝ := Nat.fib n

def rVal (i k : ℕ) : ℕ := (Nat.fib i - 1) / Nat.fib k

def claim_1 : Prop :=
  ∀ (i k p : ℕ), 3 ≤ i → 3 ≤ k →
    p ≤ rVal i k →
    (pSylvester (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) p : ℝ) =
      (1 / 2 : ℝ) *
        ((fibR i + 2 * (p : ℝ) * fibR k - 1) * fibR (i + 2) - fibR i + 1) -
      (1 / 2 : ℝ) *
        (2 * (rVal i k : ℝ) * fibR i -
          ((rVal i k : ℝ) + (p : ℝ) + 1) * ((rVal i k : ℝ) - (p : ℝ)) * fibR k) *
        fibR (k - 2)

end Audit.A2920s15
