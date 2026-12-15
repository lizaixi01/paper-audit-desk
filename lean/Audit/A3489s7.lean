import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s7

def fixedPos (N m j : ℕ) : Prop := j ≤ m ∨ N - m < j

def ckVal (N m k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.filter (fun i => (i ≤ m ∨ N - m < i) ∧ (i + k ≤ m ∨ N - m < i + k)) (Finset.Icc 1 (N - k)), s i * s (i + k)

def fkVal (N m k : ℕ) : ℤ :=
  (N : ℤ) - k - 2 * max (m - k : ℤ) 0 - max (k - (N : ℤ) + 2 * m : ℤ) 0

def bkVal (N k : ℕ) : ℤ := (((N - k) % 2 : ℕ) : ℤ)

def CkVal (N k : ℕ) (t : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), t i * t (i + k)

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    0 < N →
    k < N →
    2 * m ≤ N →
    (∀ j, 1 ≤ j → j ≤ N → s j = 1 ∨ s j = -1) →
    ((N - m ≤ k → ckVal N m k s = CkVal N k s) ∧
      (∀ (t : ℕ → ℤ),
        (∀ j, 1 ≤ j → j ≤ N → t j = 1 ∨ t j = -1) →
        (∀ j, 1 ≤ j → j ≤ N → fixedPos N m j → t j = s j) →
        |CkVal N k t| ≥ max (bkVal N k) (|ckVal N m k s| - fkVal N m k)))

end Audit.A3489s7
