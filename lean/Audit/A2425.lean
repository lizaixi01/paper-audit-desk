import Mathlib

set_option autoImplicit false

namespace Audit.A2425

/-- Auxiliary definition: number of decimal digits, with value 0 at 0. -/
def decLen (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- Auxiliary definition: reverse the base b digits of n. -/
def revB (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Auxiliary definition: the additive function v, summed over prime factors. -/
def vFun (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    (p + if 1 < n.factorization p then n.factorization p else 0)

/-- Auxiliary predicate: v-palindrome in base b in the sense of Definition 1.4. -/
def isVP (b n : ℕ) : Prop :=
  2 ≤ b ∧ 1 ≤ n ∧ ¬ b ∣ n ∧ n ≠ revB b n ∧ vFun n = vFun (revB b n)

/-- Theorem 1.1: prime v-palindromes in base 10. -/
def claim_1 : Prop :=
  ∀ p : ℕ, (Nat.Prime p ∧ isVP 10 p) ↔
    (Nat.Prime p ∧ ∃ m : ℕ, 4 ≤ m ∧ p = 5 * 10 ^ m - 1 ∧ Nat.Prime (5 * 10 ^ m - 3))

/-- Lemma 2.1: monotonicity of decimal length. -/
def claim_2 : Prop :=
  ∀ m n : ℕ, m ≤ n → decLen m ≤ decLen n

/-- Lemma 2.2: characterization of decimal length. -/
def claim_3 : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → 1 ≤ ℓ →
    (decLen n = ℓ ↔ 10 ^ (ℓ - 1) ≤ n ∧ n < 10 ^ ℓ)

/-- Lemma 2.3: decimal length of a product, with the Iverson bracket term. -/
def claim_4 : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    decLen (m * n) =
      decLen m + decLen n -
        (if m * n < 10 ^ (decLen m + decLen n - 1) then 1 else 0) ∧
    decLen m + decLen n - 1 ≤ decLen (m * n) ∧
    decLen (m * n) ≤ decLen m + decLen n

/-- Lemma 2.4: decimal length of a finite product. -/
def claim_5 : Prop :=
  ∀ (ι : Type*) (s : Finset ι) (n : ι → ℕ), 1 ≤ s.card →
    (∀ i ∈ s, 1 ≤ n i) →
    (∑ i ∈ s, decLen (n i)) - (s.card - 1) ≤ decLen (∏ i ∈ s, n i)

/-- Lemma 2.5: sum at most product for real numbers at least 2. -/
def claim_6 : Prop :=
  ∀ (ι : Type*) (s : Finset ι) (x : ι → ℝ), (∀ i ∈ s, 2 ≤ x i) →
    (∑ i ∈ s, x i) ≤ ∏ i ∈ s, x i

/-- Lemma 2.6: values of v at prime powers. -/
def claim_7 : Prop :=
  ∀ (p α : ℕ), Nat.Prime p →
    ((α = 0 ∨ α = 1) → vFun (p ^ α) ≤ p ^ α ∧ p ^ α ≤ p + α) ∧
    (1 < α → vFun (p ^ α) = p + α ∧ p + α ≤ p ^ α)

/-- Lemma 2.7: v is at most the identity and does not increase length. -/
def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n → vFun n ≤ n ∧ decLen (vFun n) ≤ decLen n

/-- Lemma 2.8(a): a logarithmic bound. -/
def claim_9 : Prop :=
  ∀ x : ℝ, -1 < x →
    Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < (x + 1) * Real.logb 2 10

/-- Lemma 2.8(b): a power bound for the logarithm of 10. -/
def claim_10 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) + 1) * Real.logb 2 10 < (10 : ℝ) ^ ((n : ℝ) - 1)

end Audit.A2425
