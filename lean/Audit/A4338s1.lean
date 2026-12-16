import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4338s1

open Set
open scoped Classical

abbrev Clocks (n : ℕ) := Fin n → ℕ → ℝ

def valid {n : ℕ} (c : Clocks n) (lo hi : ℝ) :=
  0 < lo ∧ (∀ i, c i 0 = 0) ∧
  ∀ i k, lo ≤ c i (k+1) - c i k ∧ c i (k+1) - c i k ≤ hi

def events {n : ℕ} (c : Clocks n) (i : Fin n) (k : ℕ) : Set ℝ :=
  (⋃ j, Set.range (c j)) ∩ Ico (c i k) (c i (k+1))

def claim_1 : Prop := ∀ (n : ℕ) (c : Clocks n) (lo hi : ℝ), valid c lo hi →
  ∀ (i : Fin n) (k : ℕ), (events c i k).Finite ∧
    (events c i k).ncard ≤ (⌊hi / lo⌋₊ + 1) * (n - 1) + 1

end Audit.A4338s1
