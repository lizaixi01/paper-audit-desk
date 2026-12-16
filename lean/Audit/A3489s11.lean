import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s11

def Ck (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s (i + 1) * s (i + 1 + k)

def bk (N : ℕ) (k : ℕ) : ℤ :=
  (((N - k) % 2 : ℕ) : ℤ)

def mod4rep (x : ℤ) : ℤ :=
  ((x + 1) % 4) - 1

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    1 ≤ k → k < N →
    (k ≤ m → |mod4rep ((N : ℤ) - Ck N s (N - k))| ≤ |Ck N s k|) ∧
    (m < k → k < N - m → bk N k ≤ |Ck N s k|)

end Audit.A3489s11
