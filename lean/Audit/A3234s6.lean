import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s6

noncomputable def matchingPolynomialKnn (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℝ) ^ 2 * (Nat.factorial k : ℝ)) * x ^ k

noncomputable def betaVal (t : ℕ) (x : ℝ) : ℝ :=
  1 + (t : ℝ) * x

noncomputable def alphaM_Kdd (d : ℕ) (x : ℝ) : ℝ :=
  x * deriv (matchingPolynomialKnn d) x / ((d : ℝ) ^ 2 * matchingPolynomialKnn d x)

noncomputable def lamPair (d : ℕ) (x : ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      ((x + ((d : ℝ) - 1) * x ^ 2
        - alphaM_Kdd d x * betaVal (d - 1) x * betaVal d x)
        / (((d : ℝ) - 1) * x), 0)
  | (m + 1) =>
      let curr := (lamPair d x m).1
      let nxt := (lamPair d x m).2
      let j : ℕ := d - 2 - m
      let jr : ℝ := (j : ℝ)
      let prev :=
        (- alphaM_Kdd d x * betaVal j x * (betaVal j x + jr * x / ((d : ℝ) - 1))
          + jr * x * betaVal j x / ((d : ℝ) - 1)
          + curr * ((d : ℝ) - 1 - jr + jr ^ 2 * x) / ((d : ℝ) - 1)
          - nxt * ((d : ℝ) - 1 - jr) / ((d : ℝ) - 1))
        * (((d : ℝ) - 1) / (jr ^ 2 * x))
      (prev, curr)

noncomputable def LambdaVal (d : ℕ) (x : ℝ) (t : ℕ) : ℝ :=
  if t = d - 1 then 0 else (lamPair d x (d - 2 - t)).1

noncomputable def F_d (d : ℕ) (x : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * (x * (1 - (d : ℝ) * alphaM_Kdd d x)
    + LambdaVal d x t - LambdaVal d x (t - 1))

def claim_1 : Prop :=
  ∀ (d : ℕ) (x : ℝ) (t : ℕ),
    d ≥ 2 → x > 0 → 1 ≤ t → t ≤ d - 1 →
    F_d d x t =
      (t : ℝ) * ((d : ℝ) - 1) / matchingPolynomialKnn d x
      * ∑ ℓ ∈ Finset.Icc (t - 1) (d - 2),
          ((Nat.factorial (d - 1 - t) : ℝ)
            / (Nat.factorial (ℓ + 1 - t) : ℝ))
          * x ^ (d - ℓ) * matchingPolynomialKnn ℓ x

end Audit.A3234s6
