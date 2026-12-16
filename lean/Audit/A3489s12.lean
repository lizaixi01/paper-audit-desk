import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s12

def bk (N k : ℕ) : ℤ :=
  (((N - k) % 2 : ℕ) : ℤ)

def Cval (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def cval (N m : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k),
    if (i ≤ m ∨ N - m < i) ∧ (i + k ≤ m ∨ N - m < i + k) then s i * s (i + k) else 0

def fval (N m k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) - 2 * max ((m : ℤ) - (k : ℤ)) 0 - max ((k : ℤ) - (N : ℤ) + 2 * (m : ℤ)) 0

def mod4Val (x : ℤ) : ℤ :=
  if x % 4 = 3 then -1 else x % 4

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    2 * m ≤ N →
    1 ≤ k →
    k < N →
    ((k ≤ m → max |mod4Val ((N : ℤ) - Cval N s (N - k))| (|cval N m s k| - fval N m k) ≤ |Cval N s k|) ∧
    ((m < k ∧ k < N - m) → max (bk N k) (|cval N m s k| - fval N m k) ≤ |Cval N s k|))

end Audit.A3489s12
