import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2728s55

noncomputable def muVal (x : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log x *
    ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => Nat.Prime p ∧ (p : ℝ) < x),
      (1 - 1 / (p : ℝ))

noncomputable def mVal (q : ℕ) : ℝ :=
  ⨅ (p : ℕ) (_ : Nat.Prime p ∧ q ≤ p), muVal (p : ℝ)

noncomputable def MVal (x : ℝ) : ℝ :=
  ⨆ (y : ℝ) (_ : x ≤ y), muVal y

def largestPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

noncomputable def dL (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) *
    ∏ p ∈ (Finset.range (largestPrimeFactor n)).filter Nat.Prime,
      (1 - 1 / (p : ℝ))

noncomputable def fVal (a : ℕ) : ℝ :=
  1 / ((a : ℝ) * Real.log (a : ℝ))

noncomputable def fSet (A : Set ℕ) : ℝ :=
  ∑' a : A, fVal (a : ℕ)

def isPrimitiveSet (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 1 < a) ∧ ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b

noncomputable def bVal (p : ℕ) : ℝ :=
  (Real.pi / 4) * (MVal (p : ℝ) / (mVal p) ^ 2) * muVal (p : ℝ)

noncomputable def evalGamma : ℝ :=
  Real.exp Real.eulerMascheroniConstant

noncomputable def MConst : ℝ :=
  MVal (2 * 10 ^ 9)

noncomputable def C2Val : ℝ :=
  ∑' p : {p : ℕ // Nat.Prime p ∧ 23 < p}, bVal (p : ℕ) * fVal (p : ℕ)

noncomputable def C1Val : ℝ :=
  ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
    bVal p * fVal p

noncomputable def subtotalVal : ℝ :=
  ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
    (1 / (mVal p) ^ 2) * dL p

noncomputable def prodLe (q : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (q + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

def claim_1 : Prop :=
  (∑' p : {p : ℕ // Nat.Prime p ∧ 23 < p}, bVal (p : ℕ) * fVal (p : ℕ)
    = (Real.pi / 4) * evalGamma *
      ∑' p : {p : ℕ // Nat.Prime p ∧ 23 < p},
        (MVal (p : ℝ) / (mVal (p : ℕ)) ^ 2) * dL (p : ℕ)) ∧
  (C2Val ≤ (Real.pi / 4) * (MConst * evalGamma / (muVal 23) ^ 2) * prodLe 23 ∧
    (Real.pi / 4) * (MConst * evalGamma / (muVal 23) ^ 2) * prodLe 23 ≤ 0.251136) ∧
  (∑' p : {p : ℕ // Nat.Prime p ∧ 23 < p}, dL (p : ℕ) = prodLe 23) ∧
  (C1Val = ∑ p ∈ (Finset.range 24).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 23),
      (Real.pi / 4) * (MConst / (mVal p) ^ 2) * evalGamma * dL p) ∧
  (C1Val = (Real.pi / 4) * MConst * evalGamma * subtotalVal ∧
    (Real.pi / 4) * MConst * evalGamma * subtotalVal ≤ 0.5464) ∧
  (subtotalVal
    = (1 / (muVal 7) ^ 2) *
        (∑ p ∈ (Finset.range 8).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ≤ 7), dL p)
      + (1 / (muVal 19) ^ 2) *
        (∑ p ∈ (Finset.range 20).filter (fun p => Nat.Prime p ∧ 7 < p ∧ p ≤ 19), dL p)
      + (1 / (muVal 23) ^ 2) * dL 23 ∧
    subtotalVal ≤ 0.390127) ∧
  (∀ q q' : ℕ,
    (∑ p ∈ (Finset.range (q' + 1)).filter (fun p => Nat.Prime p ∧ q < p ∧ p ≤ q'), dL p)
      = prodLe q - prodLe q') ∧
  (2 * C1Val > 0.722 ∧ (0.722 : ℝ) > 1 / Real.log 4) ∧
  ∀ A : Set ℕ, isPrimitiveSet A → 2 ∉ A → ∀ K : ℕ, 1 ≤ K →
    fSet A ≤ fVal (2 ^ K) + (2 - (2 : ℝ) ^ (1 - (K : ℝ))) * C1Val + 2 * C2Val ∧
    fSet A ≤ (2 : ℝ) ^ (-(K : ℝ)) * (1 / Real.log 4 - 2 * C1Val) + 2 * (C1Val + C2Val) ∧
    fSet A ≤ 2 * (C1Val + C2Val) ∧
    fSet A < 1.60 ∧
    2 * (C1Val + C2Val) ≤ 1.595

end Audit.A2728s55
