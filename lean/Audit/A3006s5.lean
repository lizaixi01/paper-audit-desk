import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s5

def g (n k : ℕ) : ℕ :=
  let s := (n - 2) / (2 * k - 1) + 1
  let r := (n - 2) % (2 * k - 1) + 2
  (s - 1) * Nat.choose (2 * k) 2 + Nat.choose r 2

def h_2 (n k : ℕ) : ℕ :=
  Nat.choose (2 * k - 1) 2 + 2 * (n - 2 * k + 1)

def claim_1 : Prop :=
  ∀ n k : ℕ, n ≥ 2 * k + 1 → 2 * k + 1 ≥ 5 →
    (n, k) ∉ ({(5, 2), (6, 2)} : Set (ℕ × ℕ)) →
    g n k > h_2 n k

end Audit.A3006s5
