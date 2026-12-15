import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2920s11

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

noncomputable def representationCount (a b c : ℕ) (n : ℤ) : ℕ :=
  Nat.card {x : ℕ × ℕ × ℕ // (a : ℤ) * x.1 + (b : ℤ) * x.2.1 + (c : ℤ) * x.2.2 = n}

def claim_1 : Prop :=
  ∀ i k p : ℕ, 3 ≤ i → 3 ≤ k →
    let r := (lucas i - 1) / Nat.fib k
    p ≤ r → (r, p) ≠ (0, 0) →
    IsGreatest {n : ℤ | representationCount (lucas i) (lucas (i + 2)) (lucas (i + k)) n ≤ p}
      (if ((lucas i : ℤ) - (r : ℤ) * (Nat.fib k : ℤ)) * (lucas (i + 2) : ℤ)
          ≥ (Nat.fib (k - 2) : ℤ) * (lucas i : ℤ) then
        ((lucas i : ℤ) - (r : ℤ) * (Nat.fib k : ℤ) - 1) * (lucas (i + 2) : ℤ)
          + ((r : ℤ) + (p : ℤ)) * (lucas (i + k) : ℤ) - (lucas i : ℤ)
      else
        ((Nat.fib k : ℤ) - 1) * (lucas (i + 2) : ℤ)
          + ((r : ℤ) + (p : ℤ) - 1) * (lucas (i + k) : ℤ) - (lucas i : ℤ))

end Audit.A2920s11
