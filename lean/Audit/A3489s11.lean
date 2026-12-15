import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s11

def Ck (s : ℕ → ℤ) (N k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def bk (N k : ℕ) : ℤ := ((N - k : ℕ) : ℤ) % 2

def mod4 (a : ℤ) : ℤ := (a + 1) % 4 - 1

def claim_1 : Prop :=
  ∀ (N m : ℕ) (s : ℕ → ℤ),
    (∀ i ∈ Finset.Icc 1 N, s i = 1 ∨ s i = -1) →
    ∀ k ∈ Finset.range (N - m),
      |Ck s N k| ≥
        (if k ≤ m then |mod4 ((N : ℤ) - Ck s N (N - k))| else bk N k)

end Audit.A3489s11
