import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7500

def ChainFor (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (C : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → r p q ∨ r q p

def AntichainFor (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop) (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ r p q ∧ ¬ r q p

def claim_5 : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (k i : ℕ) (α : ℝ) (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ)
      (r : (ℝ × ℝ) → (ℝ × ℝ) → Prop),
      k = ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ →
      2 ≤ i →
      i ≤ k + 1 →
      (P.card : ℝ) ≥ (⌊(2 : ℝ) ^ ((n : ℝ) + 6 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.logb 2 (n : ℝ))⌋₊ : ℝ) / (2 : ℝ) ^ (40 * k) →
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
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ i : ℕ,
      1 ≤ i →
      i ≤ ⌈(n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ →
      let K : ℕ := ⌈(n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
      Nat.choose (n + K - 4) (i * K - 2) ≤ 2 ^ (n + K - 4)

theorem choose_le_two_pow_aux (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hsum : (∑ i ∈ Finset.range (n + 1), n.choose i) = 2 ^ n := Nat.sum_range_choose n
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · have hlt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    exact Nat.zero_le _

theorem prove_claim_6 : claim_6 := by
  apply Filter.Eventually.of_forall
  intro n i hi hik
  dsimp only
  exact choose_le_two_pow_aux _ _

def claim_8 : Prop :=
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (t : ℕ) (S : ℕ → Set (ℝ × ℝ)),
      t = ⌈(n : ℝ) ^ ((1 : ℝ) / 3) / 2⌉₊ →
      (∀ r, r < t → (S r).Finite) →
      (∀ r, r < t → (S r).ncard = ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊) →
      (∀ r s, r < t → s < t → r ≠ s → Disjoint (S r) (S s)) →
      ((⋃ r ∈ Finset.range t, S r).ncard : ℝ) ≥
          (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
        (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) = (n : ℝ)

end Audit.A7500
