import Mathlib

set_option autoImplicit false

namespace Audit.A1634

/-- Auxiliary predicate: every irreducible factor of X^n-1 over K has support card 2 or 3. -/
def sparsePred (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ g : Polynomial K, Irreducible g →
    g ∣ (Polynomial.X ^ n - 1 : Polynomial K) →
    g.support.card = 2 ∨ g.support.card = 3

/-- Theorem 1.2: characterization of 3-sparsity over finite fields of odd characteristic. -/
def claim_1 : Prop :=
  ∀ (r e : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime r → Odd r → 1 ≤ e → Nat.card K = r ^ e →
    ∀ n : ℕ, 1 ≤ n → ¬ r ∣ n →
      (sparsePred K n ↔
        ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ n → ℓ ∣ (Nat.card K) ^ 2 - 1)

/-- Corollary 1.3: only finitely many primes p with X^p-1 3-sparse over an odd finite field. -/
def claim_2 : Prop :=
  ∀ (r e : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime r → Odd r → 1 ≤ e → Nat.card K = r ^ e →
    {p : ℕ | Nat.Prime p ∧ sparsePred K p}.Finite

/-- Lemma 2.1: cyclotomic iteration identity. -/
def claim_3 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (r m n : ℕ),
    Nat.Prime r → 1 ≤ m → 1 ≤ n →
    Polynomial.cyclotomic (m * r ^ n) K =
      (Polynomial.cyclotomic (m * r) K).comp (Polynomial.X ^ (r ^ (n - 1)))

/-- Lemma 2.2, first part: product of cyclotomic polynomials. -/
def claim_4 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ), 1 ≤ n →
    (Polynomial.X ^ n - 1 : Polynomial K) =
      ∏ d ∈ n.divisors, Polynomial.cyclotomic d K

/-- Lemma 2.3(a): lifting the exponent for odd prime p dividing a-1. -/
def claim_5 : Prop :=
  ∀ (p a k : ℕ), Nat.Prime p → Odd p → 2 ≤ a → 1 ≤ k → p ∣ a - 1 →
    (a ^ k - 1).factorization p = (a - 1).factorization p + k.factorization p

/-- Lemma 2.3(b): lifting the exponent for p = 2 and odd a, stated over the integers in the even case. -/
def claim_6 : Prop :=
  ∀ (a k : ℕ), 2 ≤ a → 1 ≤ k → Odd a →
    (Odd k → (a ^ k - 1).factorization 2 = (a - 1).factorization 2) ∧
    (Even k → ((a ^ k - 1).factorization 2 : ℤ) =
      ((a ^ 2 - 1).factorization 2 : ℤ) + (k.factorization 2 : ℤ) - 1)

/-- Lemma 2.4: order modulo a product of coprime moduli. -/
def claim_7 : Prop :=
  ∀ (m₁ m₂ a : ℕ) (_hm₁ : 2 ≤ m₁) (_hm₂ : 2 ≤ m₂)
    (_h12 : Nat.Coprime m₁ m₂) (ha1 : Nat.Coprime a m₁) (ha2 : Nat.Coprime a m₂)
    (ha12 : Nat.Coprime a (m₁ * m₂)), 1 ≤ a →
    orderOf (ZMod.unitOfCoprime a ha12) =
      Nat.lcm (orderOf (ZMod.unitOfCoprime a ha1)) (orderOf (ZMod.unitOfCoprime a ha2))

/-- Lemma 2.5(a): order of q modulo powers of 2, under the hypotheses of Lemma 2.5. -/
def claim_8 : Prop :=
  ∀ (q p r e : ℕ), Nat.Prime r → Odd r → 1 ≤ e → q = r ^ e →
    Nat.Prime p → Odd p → p ∣ q ^ 2 - 1 →
    ∀ (k : ℕ), 1 ≤ k → ∀ (hcop : Nat.Coprime q (2 ^ k)),
      (k ≤ (q - 1).factorization 2 → orderOf (ZMod.unitOfCoprime q hcop) = 1) ∧
      ((q - 1).factorization 2 < k →
        orderOf (ZMod.unitOfCoprime q hcop) = 2 ^ (k - (q - 1).factorization 2))

/-- Lemma 2.7: X^m - a divides X^n - 1 iff mM divides n, where M is the order of a. -/
def claim_9 : Prop :=
  ∀ (K : Type*) [Field K] [Fintype K] (m n : ℕ) (u : Kˣ), 1 ≤ m → 1 ≤ n →
    ((Polynomial.X ^ m - Polynomial.C u.val) ∣
      (Polynomial.X ^ n - 1 : Polynomial K) ↔ m * orderOf u ∣ n)

end Audit.A1634
