import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5179s2

noncomputable def stConst (j : ℕ) : ℝ :=
  Filter.limUnder Filter.atTop (fun N : ℕ =>
    (∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ j / (n : ℝ)) -
      (Real.log (N : ℝ)) ^ (j+1) / ((j : ℝ) + 1))

noncomputable def c₁ : ℝ := 1 / 6
noncomputable def c₂ : ℝ := 2 * Real.eulerMascheroniConstant - 1 / 2
noncomputable def c₃ : ℝ :=
  let g := Real.eulerMascheroniConstant
  6*g^2 - 4*g - 4*stConst 1 + 1
noncomputable def c₄ : ℝ :=
  let g := Real.eulerMascheroniConstant
  4*g^3 - 6*g^2 + 4*g - 12*g*stConst 1 + 4*stConst 1 + 2*stConst 2 - 1

noncomputable def mainTerm (a b c d x : ℝ) : ℝ :=
  a*x*(Real.log x)^3 + b*x*(Real.log x)^2 + c*x*Real.log x + d*x

noncomputable def tau (n : ℕ) : ℝ := n.divisors.card

noncomputable def hDer (j : ℕ) : ℝ :=
  (iteratedDeriv j (fun s : ℂ => (riemannZeta (2*s))⁻¹) 1).re

noncomputable def d₁ : ℝ := 1 / Real.pi^2
noncomputable def d₂ : ℝ := c₂*hDer 0 + 3*c₁*hDer 1
noncomputable def d₃ : ℝ := c₃*hDer 0 + 2*c₂*hDer 1 + 3*c₁*hDer 2
noncomputable def d₄ : ℝ := c₄*hDer 0 + c₃*hDer 1 + c₂*hDer 2 + c₁*hDer 3

noncomputable def countSq (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (tau n)^2

def claim_1 : Prop :=
  (∀ x : ℝ, 2 ≤ x → |countSq x - mainTerm d₁ d₂ d₃ d₄ x| ≤
    (973/100) * x ^ (3/4 : ℝ) * Real.log x + (73/100) * x ^ (1/2 : ℝ)) ∧
  (∀ x : ℝ, 433 ≤ x → countSq x ≤ (1/4) * x * (Real.log x)^3) ∧
  (∀ x : ℝ, 7 ≤ x → countSq x ≤ x * (Real.log x)^3)

end Audit.A5179s2
