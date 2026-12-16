import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s61

noncomputable def sigma1Q (k : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors k, (d : ℚ)

noncomputable def sOfC (c : ℕ → ℤ) (j : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors j, (d : ℚ) * (c d : ℚ)

noncomputable def etaAux (c : ℕ → ℤ) : ℕ → ℕ → ℚ
  | 0, m => if m = 0 then 1 else 0
  | fuel + 1, m =>
      if m = 0 then 1
      else -(∑ j ∈ Finset.Icc 1 m, sOfC c j * etaAux c fuel (m - j)) / (m : ℚ)

noncomputable def etaCoeff (c : ℕ → ℤ) (m : ℕ) : ℚ :=
  etaAux c (m + 1) m

noncomputable def e2Coeff (m : ℕ) : ℚ :=
  if m = 0 then 1 else -24 * sigma1Q m

noncomputable def e2nCoeff (n m : ℕ) : ℚ :=
  if m = 0 then 1
  else (24 : ℚ) / ((n : ℚ) - 1) * (sigma1Q m - if n ∣ m then sigma1Q (m / n) else 0)

noncomputable def f1ACoeff (m : ℕ) : ℚ := 0

noncomputable def f2ACoeff (m : ℕ) : ℚ :=
  (4 : ℚ) / 3 * e2nCoeff 2 m

noncomputable def f2BCoeff (m : ℕ) : ℚ :=
  2 * etaCoeff (fun n => if n % 2 = 1 then (8 : ℤ) else 4) m

noncomputable def f4ACoeff (m : ℕ) : ℚ :=
  2 * etaCoeff (fun n => if n % 4 = 0 then (4 : ℤ) else if n % 2 = 0 then 8 else 0) m

noncomputable def f4BCoeff (m : ℕ) : ℚ :=
  2 * e2nCoeff 4 m - (1 : ℚ) / 3 * e2nCoeff 2 m

noncomputable def f4CCoeff (m : ℕ) : ℚ :=
  2 * etaCoeff (fun n => if n % 4 = 0 then (4 : ℤ) else if n % 2 = 0 then 6 else 4) m

noncomputable def f8ACoeff (m : ℕ) : ℚ :=
  (7 : ℚ) / 3 * e2nCoeff 8 m - (1 : ℚ) / 2 * e2nCoeff 4 m

noncomputable def quotByEta3Aux : ℕ → (ℕ → ℚ) → ℕ → ℚ
  | 0, _, _ => 0
  | fuel + 1, g, m =>
      g m - ∑ k ∈ Finset.Icc 1 m, etaCoeff (fun _ => (3 : ℤ)) k * quotByEta3Aux fuel g (m - k)

noncomputable def quotByEta3 (g : ℕ → ℚ) (m : ℕ) : ℚ :=
  quotByEta3Aux (m + 1) g m

noncomputable def fTwoCoeff (m : ℕ) : ℚ :=
  ∑ a ∈ Finset.Icc 1 (2 * m), ∑ b ∈ Finset.Icc 1 (2 * m),
    if b < a ∧ a * b = 2 * m ∧ a % 2 ≠ b % 2 then (-1 : ℚ) ^ a * (b : ℚ) else 0

noncomputable def h1AQ (m : ℕ) : ℚ :=
  quotByEta3 (fun t => 48 * fTwoCoeff t - 2 * e2Coeff t) m

noncomputable def hdiffQ (f : ℕ → ℚ) (m : ℕ) : ℚ :=
  quotByEta3 (fun t => -f t) m

noncomputable def h2AQ (m : ℕ) : ℚ :=
  hdiffQ f2ACoeff m + (8 : ℚ) / 24 * h1AQ m

noncomputable def h2BQ (m : ℕ) : ℚ :=
  hdiffQ f2BCoeff m + (0 : ℚ) / 24 * h1AQ m

noncomputable def h4AQ (m : ℕ) : ℚ :=
  hdiffQ f4ACoeff m + (0 : ℚ) / 24 * h1AQ m

noncomputable def h4BQ (m : ℕ) : ℚ :=
  hdiffQ f4BCoeff m + (4 : ℚ) / 24 * h1AQ m

noncomputable def h4CQ (m : ℕ) : ℚ :=
  hdiffQ f4CCoeff m + (0 : ℚ) / 24 * h1AQ m

noncomputable def h8AQ (m : ℕ) : ℚ :=
  hdiffQ f8ACoeff m + (2 : ℚ) / 24 * h1AQ m

noncomputable def qexpOfCoeff (c : ℕ → ℚ) (τ : ℂ) : ℂ :=
  ∑' m : ℕ, (c m : ℂ) * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ)) ^ m

noncomputable def isWeight2Gamma016 (F : ℂ → ℂ) : Prop :=
  ∀ a b c d : ℤ, a * d - b * c = 1 → (16 : ℤ) ∣ c →
    ∀ τ : ℂ, 0 < τ.im →
      F (((a : ℂ) * τ + (b : ℂ)) / ((c : ℂ) * τ + (d : ℂ))) =
        ((c : ℂ) * τ + (d : ℂ)) ^ 2 * F τ

def claim_1 : Prop :=
  (∀ n : ℕ,
    (∃ k : ℤ, h4CQ n - h8AQ n = 2 * (k : ℚ)) ∧
    (∃ k : ℤ, h4BQ n - (2 * h8AQ n - h4CQ n) = 4 * (k : ℚ)) ∧
    (∃ k : ℤ, h4AQ n - (h4BQ n + 2 * h4CQ n - 2 * h8AQ n) = 8 * (k : ℚ)) ∧
    (∃ k : ℤ, h2BQ n - (3 * h4AQ n + 4 * h4BQ n + 2 * h4CQ n + 8 * h8AQ n) = 16 * (k : ℚ)) ∧
    (∃ k : ℤ, h2AQ n - (-h2BQ n + 4 * h4AQ n + 6 * h4BQ n - 8 * h8AQ n) = 64 * (k : ℚ)) ∧
    (∃ k : ℤ, h1AQ n - (7 * h2AQ n - 6 * h2BQ n + 8 * h4AQ n + 24 * h4BQ n + 32 * h4CQ n - 64 * h8AQ n) = 1024 * (k : ℚ))) ∧
  (∀ m : ℕ,
    (∃ k : ℤ, 2 * f4CCoeff m - (2 * f8ACoeff m + e2nCoeff 2 m) = 4 * (k : ℚ)) ∧
    (∃ k : ℤ, f4BCoeff m - (2 * f8ACoeff m - f4CCoeff m) = 4 * (k : ℚ)) ∧
    (∃ k : ℤ, f4ACoeff m - (f4BCoeff m + 2 * f4CCoeff m - 2 * f8ACoeff m) = 8 * (k : ℚ)) ∧
    (∃ k : ℤ, f2BCoeff m - (3 * f4ACoeff m + 4 * f4BCoeff m + 2 * f4CCoeff m + 8 * f8ACoeff m + 8 * e2nCoeff 2 m) = 16 * (k : ℚ)) ∧
    (∃ k : ℤ, f2ACoeff m - (-f2BCoeff m + 4 * f4ACoeff m + 6 * f4BCoeff m - 8 * f8ACoeff m) = 64 * (k : ℚ)) ∧
    (∃ k : ℤ, 7 * f2ACoeff m - 6 * f2BCoeff m + 8 * f4ACoeff m + 24 * f4BCoeff m + 32 * f4CCoeff m - 64 * f8ACoeff m = 1024 * (k : ℚ))) ∧
  isWeight2Gamma016 (qexpOfCoeff f2ACoeff) ∧
  isWeight2Gamma016 (qexpOfCoeff f2BCoeff) ∧
  isWeight2Gamma016 (qexpOfCoeff f4ACoeff) ∧
  isWeight2Gamma016 (qexpOfCoeff f4BCoeff) ∧
  isWeight2Gamma016 (qexpOfCoeff f4CCoeff) ∧
  isWeight2Gamma016 (qexpOfCoeff f8ACoeff) ∧
  isWeight2Gamma016 (qexpOfCoeff (e2nCoeff 2))

end Audit.A2892s61
