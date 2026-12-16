import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1892s5

def kPathEdge (k n i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ i ≠ j ∧
    ((i ≤ k ∧ j ≤ k) ∨
      (k + 1 ≤ i ∧ i - k ≤ j ∧ j < i) ∨
      (k + 1 ≤ j ∧ j - k ≤ i ∧ i < j))

instance (k n i j : ℕ) : Decidable (kPathEdge k n i j) :=
  inferInstanceAs (Decidable
    (1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ i ≠ j ∧
      ((i ≤ k ∧ j ≤ k) ∨
        (k + 1 ≤ i ∧ i - k ≤ j ∧ j < i) ∨
        (k + 1 ≤ j ∧ j - k ≤ i ∧ i < j))))

def kPathDegree (k n i : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => kPathEdge k n i j)).card

def kPathProd2 (k n : ℕ) : ℕ :=
  ∏ p ∈ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun p => p.1 < p.2 ∧ kPathEdge k n p.1 p.2),
    kPathDegree k n p.1 * kPathDegree k n p.2

def claim_1 : Prop :=
  ∀ (k n : ℕ), 1 ≤ k → 1 ≤ n → k ≤ n → k + 1 ≤ n → n ≤ 2 * k →
    kPathProd2 k n = (n - 1) ^ (n - 1) * ∏ i ∈ Finset.Icc k (n - 2), i ^ (2 * i)

end Audit.A1892s5
