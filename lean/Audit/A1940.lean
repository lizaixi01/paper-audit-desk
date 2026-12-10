import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1940

noncomputable def chooseThree (x : ℝ) : ℝ := x*(x-1)*(x-2)/6
noncomputable def u (x : ℝ) : ℝ := (1+Real.sqrt (1+8*x))/2

noncomputable def fFour (x : ℝ) : ℝ :=
  if u x < 2 then 0 else chooseThree (u x)

noncomputable def printedDerivative (x : ℝ) : ℝ :=
  (2/Real.sqrt (1+8*x)) *
    ((u x-1)*(u x-2) + u x*(u x-2) + u x*(u x-1))

def claim_1 : Prop :=
  ∀ b d : ℝ, 0 < b → b ≤ d →
    let n := d+1+b
    chooseThree n - n*b*d/2 =
      chooseThree (d+1) + chooseThree b - b*(d+1-b)/2 ∧
    chooseThree n - n*b*d/2 < chooseThree (d+1) + chooseThree b

def claim_2 : Prop := deriv fFour 3 = printedDerivative 3

end Audit.A1940
