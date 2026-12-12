import Mathlib

set_option autoImplicit false

namespace Audit.A2532s3

open BigOperators

noncomputable def fall (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - (i : ℝ))

noncomputable def fallLam (x lam : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (x - (i : ℝ) * lam)

noncomputable def S2Lam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => S2Lam lam n m + (((m : ℝ) + 1) - (n : ℝ) * lam) * S2Lam lam n (m + 1)

noncomputable def DLam (n : ℕ) (lam x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * fall (lam - 1) j / ((j : ℝ) + 1) * fall x (n - j)

noncomputable def betA (lam : ℝ) (j : ℕ) : ℝ :=
  fallLam 1 lam (j + 1) / ((j : ℝ) + 1)

noncomputable def betNext (lam : ℝ) (prev : List ℝ) : ℝ :=
  if prev.length = 0 then 1 else
    - ∑ j ∈ Finset.Icc 1 prev.length, (Nat.choose prev.length j : ℝ) * betA lam j * (prev[prev.length - j]?.getD 0)

noncomputable def betList (lam : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => betList lam n ++ [betNext lam (betList lam n)]

noncomputable def betNum (lam : ℝ) (n : ℕ) : ℝ :=
  (betList lam (n + 1))[n]?.getD 0

noncomputable def betaLam (n : ℕ) (lam x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * betNum lam j * fallLam x lam (n - j)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam x : ℝ),
    betaLam n lam x = ∑ m ∈ Finset.range (n + 1), DLam m lam x * S2Lam lam n m

end Audit.A2532s3
