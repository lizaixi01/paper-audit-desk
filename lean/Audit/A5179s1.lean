import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5179s1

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

noncomputable def fourth (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, tau p.1 * tau p.2

noncomputable def count4 (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, fourth n

def claim_1 : Prop :=
  (∀ x : ℝ, 2 ≤ x → |count4 x - mainTerm c₁ c₂ c₃ c₄ x| ≤
    (448/100) * x ^ (3/4 : ℝ) * Real.log x) ∧
  (∀ x : ℝ, 193 ≤ x → count4 x ≤ (1/3) * x * (Real.log x)^3)

end Audit.A5179s1
