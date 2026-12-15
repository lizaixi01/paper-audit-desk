import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s8

def labsC (N k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k), s i * s (i + k)

def labsc (N m k : ℕ) (s : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 (N - k),
    if (i ≤ m ∨ N - m < i) ∧ (i + k ≤ m ∨ N - m < i + k) then s i * s (i + k) else 0

def labsf (N m k : ℕ) : ℤ :=
  ((N : ℤ) - (k : ℤ)) - 2 * max ((m : ℤ) - (k : ℤ)) 0 -
    max ((k : ℤ) - (N : ℤ) + 2 * (m : ℤ)) 0

def labsb (N k : ℕ) : ℤ := (((N - k) % 2 : ℕ) : ℤ)

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : ℕ → ℤ),
    2 * m ≤ N → k < N →
    (∀ i : ℕ, 1 ≤ i → i ≤ N → s i = 1 ∨ s i = -1) →
    ∀ t : ℕ → ℤ,
      (∀ i : ℕ, 1 ≤ i → i ≤ N → t i = 1 ∨ t i = -1) →
      (∀ i : ℕ, 1 ≤ i → i ≤ N → (i ≤ m ∨ N - m < i) → t i = s i) →
      max (labsb N k) (|labsc N m k s| - labsf N m k) ≤ |labsC N k t|

end Audit.A3489s8
