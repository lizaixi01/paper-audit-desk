import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s2

def bk (N k : ℕ) : ℤ := (((N - k) % 2 : ℕ) : ℤ)

def Ck (N : ℕ) (s : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s (i + 1) * s (i + 1 + k)

def energy (N : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 N, (Ck N s k) ^ 2

def merit (N : ℕ) (s : ℕ → ℤ) : ℚ :=
  (N : ℚ) ^ 2 / (2 * (energy N s : ℚ))

def isBarker (N : ℕ) (s : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < N → |Ck N s k| = bk N k

def claim_1 : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℤ),
    (∀ i : ℕ, i < N → s (i + 1) = 1 ∨ s (i + 1) = -1) →
    isBarker N s →
    merit N s = if Even N then (N : ℚ) else (N : ℚ) ^ 2 / ((N : ℚ) - 1)

end Audit.A3489s2
