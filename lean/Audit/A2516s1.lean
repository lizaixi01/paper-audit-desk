import Mathlib

set_option autoImplicit false

namespace Audit.A2516s1

noncomputable def fallR (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallR x n * (x - (n : ℝ))

noncomputable def onePlusPow (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => fallR x n / (Nat.factorial n : ℝ)

noncomputable def expSer (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => a ^ n / (Nat.factorial n : ℝ)

noncomputable def xSer : PowerSeries ℝ := PowerSeries.X

noncomputable def logLamDivTSer (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => fallR lam (n + 1) / (lam * (Nat.factorial (n + 1) : ℝ))

noncomputable def tOverLogSer (lam : ℝ) : PowerSeries ℝ :=
  (logLamDivTSer lam)⁻¹

noncomputable def degType2Factor (lam : ℝ) : PowerSeries ℝ :=
  (2 + xSer) * (1 + xSer)⁻¹ * tOverLogSer lam

noncomputable def bDeg (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * PowerSeries.coeff n ((tOverLogSer lam) ^ r * onePlusPow x)

noncomputable def bStarDeg (lam : ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * PowerSeries.coeff n (degType2Factor lam * onePlusPow x)

noncomputable def expDiffDivSer : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((1 : ℝ) - (-1 : ℝ) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ)

noncomputable def type2Bern (x : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) * PowerSeries.coeff n (expDiffDivSer⁻¹ * expSer x)

noncomputable def stirling2 (n k : ℕ) : ℝ :=
  (Nat.factorial k : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (j : ℝ) ^ n

noncomputable def claim_1 : Prop :=
  ∀ (lam x : ℝ) (n r : ℕ), lam ≠ 0 → 0 < r →
    (degType2Factor lam * onePlusPow x =
      tOverLogSer lam * onePlusPow x * (1 + (1 + xSer)⁻¹)) ∧
    (degType2Factor lam * onePlusPow x =
      tOverLogSer lam * onePlusPow x + tOverLogSer lam * onePlusPow (x - 1)) ∧
    bStarDeg lam x n = bDeg lam 1 x n + bDeg lam 1 (x - 1) n ∧
    (∑ m ∈ Finset.range (n + 1), bDeg lam r x m * stirling2 n m) =
      ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℝ) * type2Bern (2 * x / lam - (r : ℝ)) (n - m) * lam ^ (n - m) * (stirling2 (m + r) r / (Nat.choose (m + r) r : ℝ)) * (2 : ℝ) ^ ((m : ℤ) + (r : ℤ) - (n : ℤ))

end Audit.A2516s1
