import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4637

noncomputable def divisorSum (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ)

def robinIneq (n : ℕ) : Prop :=
  divisorSum n / n < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)

def powerFree (t n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ p ^ t ∣ n

def exceptionsA : Finset ℕ :=
  {1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 48, 60, 72, 84, 120,
   180, 240, 360, 840, 2520, 5040}

noncomputable def dedekind (t n : ℕ) : ℝ :=
  (n : ℝ) * ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range t, 1 / (p : ℝ) ^ j

noncomputable def normalizedPsi (t n : ℕ) : ℝ :=
  dedekind t n / ((n : ℝ) * Real.log (Real.log n))

noncomputable def primeAt (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

noncomputable def firstPrimesProduct (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

def claim_1 : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 5041 ≤ n → robinIneq n

def claim_2 : Prop :=
  ∀ n : ℕ, 5041 ≤ n → powerFree 21 n → robinIneq n

def claim_3 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ exceptionsA →
    divisorSum n / n < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n) *
      (1 + (0.0094243 : ℝ) / Real.log (Real.log n) ^ 3)

def claim_4 : Prop :=
  ∀ n : ℕ, 5041 ≤ n →
    (n.factorization 2 ≤ 20 ∨ n.factorization 5 ≤ 8 ∨
      (∃ p : ℕ, p.Prime ∧ 11 < p ∧ p ≤ 19 ∧ n.factorization p ≤ 4) ∨
      (∃ p : ℕ, p.Prime ∧ 19 < p ∧ p ≤ 41 ∧ n.factorization p ≤ 3) ∨
      (∃ p : ℕ, p.Prime ∧ 41 < p ∧ p ≤ 139 ∧ n.factorization p ≤ 2) ∨
      (∃ p : ℕ, p.Prime ∧ 139 < p ∧ p ≤ 1777 ∧ n.factorization p = 1)) →
    robinIneq n

def claim_5 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ n : ℕ, 0 < n → powerFree t n → divisorSum n ≤ dedekind t n

def claim_6 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
    firstPrimesProduct k ≤ n → n < firstPrimesProduct (k + 1) →
      normalizedPsi t n ≤ normalizedPsi t (firstPrimesProduct k)

def claim_7 : Prop :=
  let k₀ : ℕ := 999999476056
  primeAt k₀ = 29996208012611 ∧
    ∀ n : ℕ, 5041 ≤ n → n ≤ firstPrimesProduct k₀ → robinIneq n

def claim_8 : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∀ k : ℕ, 0 < k →
    ∃ tailValue : ℝ,
      HasProd (fun p : {p : ℕ // p.Prime ∧ primeAt k < p} =>
        (1 - 1 / (p.val : ℝ) ^ t)⁻¹) tailValue ∧
      normalizedPsi t (firstPrimesProduct k) =
        tailValue / ((riemannZeta (t : ℂ)).re * Real.log (Chebyshev.theta (primeAt k))) *
          ∏ p ∈ (Finset.range (primeAt k + 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

def claim_9 : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 0 < n → ¬ powerFree 21 n → robinIneq n

def claim_10 : Prop :=
  ∀ n : ℕ, 0 < n → n ∉ exceptionsA ∪ ({3, 720} : Finset ℕ) →
    divisorSum n / n < (1 + (3.15367 : ℝ) / 10 ^ 7) *
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log n)

end Audit.A4637
