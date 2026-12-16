import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5179

noncomputable def stieltjesCoeff (j : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun N : ℕ =>
    (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ^ j / (n : ℝ)) -
      Real.log (N : ℝ) ^ (j+1) / ((j : ℝ) + 1))

noncomputable def cOne : ℝ := 1 / 6
noncomputable def cTwo : ℝ := 2 * stieltjesCoeff 0 - 1 / 2
noncomputable def cThree : ℝ :=
  let g := stieltjesCoeff 0
  6*g^2 - 4*g - 4*stieltjesCoeff 1 + 1
noncomputable def cFour : ℝ :=
  let g := stieltjesCoeff 0
  let u := stieltjesCoeff 1
  4*g^3 - 6*g^2 + 4*g - 12*g*u + 4*u + 2*stieltjesCoeff 2 - 1

noncomputable def divFourSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ a ∈ n.divisors,
    (a.divisors.card : ℝ) * ((n / a).divisors.card : ℝ)

noncomputable def divSquareSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)^2

noncomputable def logMain (a b c d x : ℝ) : ℝ :=
  x * (a * Real.log x ^ 3 + b * Real.log x ^ 2 + c * Real.log x + d)

def claim_1 : Prop :=
  (∀ x : ℝ, 2 ≤ x →
    |divFourSum x - logMain cOne cTwo cThree cFour x| ≤
      4.48 * x ^ (3/4 : ℝ) * Real.log x) ∧
  (∀ x : ℝ, 193 ≤ x → divFourSum x ≤ 1/3 * x * Real.log x ^ 3)

noncomputable def hDer (j : ℕ) : ℝ :=
  iteratedDeriv j (fun s : ℝ => ((riemannZeta ((2 : ℂ) * s))⁻¹).re) 1

noncomputable def dOne : ℝ := 1 / Real.pi^2
noncomputable def dTwo : ℝ := cTwo*hDer 0 + 3*cOne*hDer 1
noncomputable def dThree : ℝ := cThree*hDer 0 + 2*cTwo*hDer 1 + 3*cOne*hDer 2
noncomputable def dFour : ℝ :=
  cFour*hDer 0 + cThree*hDer 1 + cTwo*hDer 2 + cOne*hDer 3

def claim_2 : Prop :=
  (∀ x : ℝ, 2 ≤ x →
    |divSquareSum x - logMain dOne dTwo dThree dFour x| ≤
      9.73 * x ^ (3/4 : ℝ) * Real.log x + 0.73 * x ^ (1/2 : ℝ)) ∧
  (∀ x : ℝ, 433 ≤ x → divSquareSum x ≤ 1/4 * x * Real.log x ^ 3) ∧
  (∀ x : ℝ, 7 ≤ x → divSquareSum x ≤ x * Real.log x ^ 3)

end Audit.A5179
