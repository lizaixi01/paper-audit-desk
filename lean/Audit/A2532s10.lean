import Mathlib

set_option autoImplicit false

namespace Audit.A2532s10

noncomputable def fallLam (x lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallLam x lam n * (x - (n : ℝ) * lam)

noncomputable def stirling1Lam (lam : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => fun k => match k with
    | 0 => 0
    | k + 1 => stirling1Lam lam n k + ((k + 1 : ℝ) * lam - (n : ℝ)) * stirling1Lam lam n (k + 1)

noncomputable def seriesPowCoeff (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | r + 1, m => ∑ i ∈ Finset.range (m + 1), a i * seriesPowCoeff a r (m - i)

noncomputable def aCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  fallLam 1 lam (n + 1) / (n + 1).factorial

noncomputable def logLamCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  fallLam (lam - 1) 1 n / (n + 1).factorial

noncomputable def degBernoulliCoeffList (lam : ℝ) (r : ℕ) (x : ℝ) : ℕ → List ℝ
  | 0 => []
  | n + 1 =>
      let prev := degBernoulliCoeffList lam r x n
      let nextVal := fallLam x lam n / n.factorial -
        ∑ m ∈ Finset.range n, seriesPowCoeff (aCoeff lam) r (n - m) * (prev[m]?).getD 0
      prev ++ [nextVal]

noncomputable def degBernoulliPoly (k : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  ((degBernoulliCoeffList lam r x (k + 1))[k]?).getD 0 * k.factorial

noncomputable def degDaeheePoly (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  n.factorial * ∑ m ∈ Finset.range (n + 1),
    seriesPowCoeff (logLamCoeff lam) r m * (fallLam x 1 (n - m) / (n - m).factorial)

def claim_1 : Prop :=
  ∀ (n : ℕ) (lam : ℝ) (r : ℕ) (x : ℝ),
    degDaeheePoly n lam r x =
      ∑ k ∈ Finset.range (n + 1), degBernoulliPoly k lam r x * stirling1Lam lam n k

end Audit.A2532s10
