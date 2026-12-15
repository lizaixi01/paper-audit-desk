import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2728s55

open BigOperators Real Set

noncomputable def primeBelow (x : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil x)).filter (fun p => p.Prime ∧ (p : ℝ) < x)

noncomputable def mertensMu (x : ℝ) : ℝ :=
  Real.exp Real.eulerMascheroniConstant * Real.log x *
    ∏ q ∈ primeBelow x, (1 - 1 / (q : ℝ))

noncomputable def muInf (q : ℕ) : ℝ :=
  sInf {v | ∃ p : ℕ, p.Prime ∧ q ≤ p ∧ v = mertensMu (p : ℝ)}

noncomputable def muSup (x : ℝ) : ℝ :=
  sSup {v | ∃ y : ℝ, x ≤ y ∧ v = mertensMu y}

noncomputable def dL (p : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∏ q ∈ primeBelow (p : ℝ), (1 - 1 / (q : ℝ))

noncomputable def ff (p : ℕ) : ℝ := 1 / ((p : ℝ) * Real.log (p : ℝ))

noncomputable def bfun (p : ℕ) : ℝ :=
  (Real.pi / 4) * (muSup (p : ℝ) / (muInf p) ^ 2) * mertensMu (p : ℝ)

noncomputable def sumP (S : ℕ → Prop) (g : ℕ → ℝ) : ℝ := by
  classical
  exact ∑' p, if h : S p then g p else 0

noncomputable def C2 : ℝ :=
  sumP (fun p => p.Prime ∧ 23 < p) (fun p => bfun p * ff p)

noncomputable def C1 : ℝ :=
  sumP (fun p => p.Prime ∧ 2 < p ∧ p ≤ 23) (fun p => bfun p * ff p)

noncomputable def Mval : ℝ := muSup 2000000000

noncomputable def prodLe (n : ℕ) : ℝ :=
  ∏ q ∈ primeBelow ((n : ℕ) + 1 : ℝ), (1 - 1 / (q : ℝ))

def Primitive (A : Set ℕ) : Prop :=
  (∀ a ∈ A, 1 < a) ∧ ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ¬ (a ∣ a')

noncomputable def fA (A : Set ℕ) : ℝ := by
  classical
  exact ∑' a, if a ∈ A then ff a else 0

def claim_1 : Prop :=
  (Mval = 1.001
    ∧ C2 = (Real.pi / 4) * Real.exp Real.eulerMascheroniConstant *
        sumP (fun p => p.Prime ∧ 23 < p)
          (fun p => (muSup (p : ℝ) / (muInf p) ^ 2) * dL p)
    ∧ C2 ≤ (Real.pi / 4) * (Mval * Real.exp Real.eulerMascheroniConstant /
        (mertensMu (23 : ℝ)) ^ 2) * prodLe 23
    ∧ (Real.pi / 4) * (Mval * Real.exp Real.eulerMascheroniConstant /
        (mertensMu (23 : ℝ)) ^ 2) * prodLe 23 = 0.251135
    ∧ C1 = sumP (fun p => p.Prime ∧ 2 < p ∧ p ≤ 23)
        (fun p => (Real.pi / 4) * (Mval / (muInf p) ^ 2) *
          Real.exp Real.eulerMascheroniConstant * dL p)
    ∧ sumP (fun p => p.Prime ∧ 2 < p ∧ p ≤ 23)
        (fun p => (Real.pi / 4) * (Mval / (muInf p) ^ 2) *
          Real.exp Real.eulerMascheroniConstant * dL p)
        = (Real.pi / 4) * Mval * Real.exp Real.eulerMascheroniConstant * 0.39012
    ∧ (Real.pi / 4) * Mval * Real.exp Real.eulerMascheroniConstant * 0.39012
        = 0.5463
    ∧ sumP (fun p => p.Prime ∧ 2 < p ∧ p ≤ 23)
        (fun p => (1 / (muInf p) ^ 2) * dL p)
        = (1 / (mertensMu (7 : ℝ)) ^ 2) *
            sumP (fun p => p.Prime ∧ 2 < p ∧ p ≤ 7) (fun p => dL p)
          + (1 / (mertensMu (19 : ℝ)) ^ 2) *
            sumP (fun p => p.Prime ∧ 7 < p ∧ p ≤ 19) (fun p => dL p)
          + (1 / (mertensMu (23 : ℝ)) ^ 2) * dL 23
    ∧ ((1 / (mertensMu (7 : ℝ)) ^ 2) *
            sumP (fun p => p.Prime ∧ 2 < p ∧ p ≤ 7) (fun p => dL p)
          + (1 / (mertensMu (19 : ℝ)) ^ 2) *
            sumP (fun p => p.Prime ∧ 7 < p ∧ p ≤ 19) (fun p => dL p)
          + (1 / (mertensMu (23 : ℝ)) ^ 2) * dL 23) = 0.390126
    ∧ 2 * C1 > 0.722
    ∧ 0.722 > 1 / Real.log 4)
  ∧ ∀ (A : Set ℕ), Primitive A → 2 ∉ A → ∀ K : ℕ, 1 ≤ K → 2 ^ K ∈ A →
      (fA A ≤ ff (2 ^ K) + (2 - (2 : ℝ) ^ ((1 : ℤ) - (K : ℤ))) * C1 + 2 * C2
        ∧ ff (2 ^ K) + (2 - (2 : ℝ) ^ ((1 : ℤ) - (K : ℤ))) * C1 + 2 * C2
            ≤ (2 : ℝ) ^ (-(K : ℤ)) * (1 / Real.log 4 - 2 * C1) + 2 * (C1 + C2)
        ∧ (2 : ℝ) ^ (-(K : ℤ)) * (1 / Real.log 4 - 2 * C1) + 2 * (C1 + C2)
            ≤ 2 * (C1 + C2)
        ∧ 2 * (C1 + C2) ≤ 1.595)

end Audit.A2728s55
