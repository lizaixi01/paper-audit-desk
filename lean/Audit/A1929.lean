import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Audit.A1929

def lowerDiscriminant (k n : ℝ) : ℝ := 4*(k-1)*n - (3*k^2-2*k-1)
def upperDiscriminant (k n : ℝ) : ℝ := 4*(k-1)*n - (3*k^2-2*k-5)

def oddPolynomial (k n t : ℝ) : ℝ :=
  t^3 - (k-1)*t^2 - ((k-1)*n-(k^2-k-1))*t + k-1

def claim_1 : Prop :=
  ∀ k n r x y : ℝ, 2 ≤ k → k ≤ n → 0 < x → 0 < y →
    r*x = (k-2)*x + (n-k+1)*y → r*y = (k-1)*x + y →
    r = (k-1 + Real.sqrt (upperDiscriminant k n))/2 ∧
    (k-1 + Real.sqrt (lowerDiscriminant k n))/2 < r

def claim_2 : Prop :=
  ∀ k n r x y z : ℝ, 2 ≤ k → k ≤ n → 0 < x → k-1 < r →
    r*x = (k-2)*x + (n-k)*y + z → r*y = (k-1)*x + y → r*z = (k-1)*x →
    oddPolynomial k n r = 0 ∧
    (∀ t : ℝ, oddPolynomial k n t = 0 → t ≤ r) ∧
    (k-1 + Real.sqrt (lowerDiscriminant k n))/2 < r ∧
    r < (k-1 + Real.sqrt (upperDiscriminant k n))/2

end Audit.A1929
