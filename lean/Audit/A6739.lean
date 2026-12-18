import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6739

def ChainFor (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → r p q ∨ r q p

def AntichainFor (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ r p q ∧ ¬ r q p

def claim_5 : Prop :=
  ∀ (n n0 k i : ℕ) (α : ℝ) (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ)
    (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop),
    n0 ≤ n →
    2 ≤ i →
    i ≤ k + 1 →
    α = 3 * (n : ℝ) ^ ((-1 : ℝ) / 3) * Real.logb 2 (n : ℝ) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P,
      p ≠ q → p ≠ s → q ≠ s →
      ¬ (s ∈ affineSpan ℝ ({p, q} : Set (ℝ × ℝ)))) →
    (∀ p q, r p q ↔ p ≠ q ∧ q ∈ convexHull ℝ ({a, b, p} : Set (ℝ × ℝ))) →
    (∀ p ∈ P, ¬ r p p) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ s ∈ P, r p q → r q s → r p s) →
    (∃ C ⊆ P, ChainFor r C ∧ (P.card : ℝ) ^ (1 - α) ≤ (C.card : ℝ)) ∨
    (∃ A ⊆ P, AntichainFor r A ∧ (P.card : ℝ) ^ α ≤ (A.card : ℝ))

def claim_6 : Prop :=
  ∀ (n i : ℕ),
    1 ≤ n →
    1 ≤ i →
    i ≤ ⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ →
    let K : ℕ := ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
    Nat.choose (n + K - 4) (i * K - 2) ≤ 2 ^ (n + K - 4)

def claim_8 : Prop :=
  ∀ (n t : ℕ) (S : ℕ → Set (ℝ × ℝ)),
    t = ⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ →
    (∀ r, r < t → (S r).Finite) →
    (∀ r, r < t → (S r).ncard = ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊) →
    (∀ r s, r < t → s < t → r ≠ s → Disjoint (S r) (S s)) →
    ((⋃ r ∈ Finset.range t, S r).ncard : ℝ) ≥
        (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
      (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) = (n : ℝ)

end Audit.A6739
