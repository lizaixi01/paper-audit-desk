import Mathlib

set_option autoImplicit false

namespace Audit.A2443s2

noncomputable def quadChar {K : Type} [Field K] [DecidableEq K] (x : K) : ℤ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

def deltaCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (a b : K) : ℕ :=
  Fintype.card {x : K // F (x + a) - F x = b}

def omegaCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (i : ℕ) : ℕ :=
  Fintype.card {ab : K × K // deltaCount F ab.1 ab.2 = i}

def diffUniformity {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : ℕ :=
  (Finset.univ.filter fun ab : K × K => ab.1 ≠ 0).sup fun ab => deltaCount F ab.1 ab.2

noncomputable def lambdaSum {K : Type} [Field K] [Fintype K] [DecidableEq K] : ℤ :=
  ∑ x : K, quadChar (x * (x ^ 2 - 2 * x - 1))

def fOne {K : Type} [Field K] (e : ℕ) (x : K) : K :=
  x ^ e + x ^ 2

def isAPN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) : Prop :=
  diffUniformity F = 2

def apnUniqueCase : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    p.Prime → Odd p → Odd n → 0 < n → p ^ n ≡ 3 [MOD 4] → Fintype.card K = p ^ n →
    diffUniformity (fOne (K := K) ((p ^ n + 3) / 2)) = 2 → p ^ n = 7

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K],
    p.Prime → Odd p → Odd n → 0 < n → p ^ n ≡ 3 [MOD 4] → Fintype.card K = p ^ n →
    |(lambdaSum (K := K) : ℝ)| ≤ 2 * (((p : ℝ) ^ n) ^ ((1 : ℝ) / 2)) ∧
    ((omegaCount (fOne (K := K) ((p ^ n + 3) / 2)) 2 : ℝ) ≥
      (1 / 8) * ((((p ^ n : ℕ) : ℝ) - 1) * ((((p ^ n : ℕ) : ℝ) + 1) - 4 * (p : ℝ) ^ ((n : ℝ) / 2)))) ∧
    ((0 : ℝ) < (omegaCount (fOne (K := K) ((p ^ n + 3) / 2)) 2 : ℝ) ↔ 11 ≤ p ^ n) ∧
    (p ^ n = 7 →
      diffUniformity (fOne (K := K) ((p ^ n + 3) / 2)) = 2 ∧
      omegaCount (fOne (K := K) ((p ^ n + 3) / 2)) 0 = 18 ∧
      omegaCount (fOne (K := K) ((p ^ n + 3) / 2)) 1 = 12 ∧
      omegaCount (fOne (K := K) ((p ^ n + 3) / 2)) 2 = 18 ∧
      omegaCount (fOne (K := K) ((p ^ n + 3) / 2)) 7 = 1 ∧
      isAPN (fOne (K := K) ((p ^ n + 3) / 2)) ∧
      apnUniqueCase)

end Audit.A2443s2
