import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2498s16

def lloydPsi (k x m : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (t + 1),
    (-1 : ℚ) ^ j * (2 : ℚ) ^ (t - j) * (x.choose j : ℚ) * ((m - x).choose (t - j) : ℚ)

def binomSum (m k : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 k, (2 : ℚ) ^ j * (m.choose j : ℚ)

def centralW (m : ℕ) : ℚ :=
  (3 : ℚ) ^ m - (3 : ℚ) ^ (m - 1)

def nzWeights (m k : ℕ) : Finset ℚ :=
  (insert (binomSum m k)
    (insert (centralW m)
      ((Finset.Icc 1 m).image fun i => centralW m + lloydPsi k i m - 1))).erase 0

def claim_1 : Prop :=
  (∀ m k : ℕ, 1 ≤ k → k ≤ m → (nzWeights m k).card ≤ m + 2) ∧
  (∀ x : ℕ, lloydPsi 2 x 5 = 9 * (x : ℚ) ^ 2 / 2 - 63 * (x : ℚ) / 2 + 51) ∧
  (∀ x ∈ ({2, 5} : Finset ℕ), lloydPsi 2 x 5 = 6) ∧
  (∀ x ∈ ({3, 4} : Finset ℕ), lloydPsi 2 x 5 = -3) ∧
  ((nzWeights 7 2).card = 5) ∧
  (∀ x ∈ Finset.Icc 1 7, ∀ y ∈ Finset.Icc 1 7,
    lloydPsi 2 x 7 = lloydPsi 2 y 7 → x = y) ∧
  ((nzWeights 7 2).card = 9)

end Audit.A2498s16
