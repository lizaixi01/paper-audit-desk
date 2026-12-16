import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4637s1

/-!
# A4637s1 (second version): Proposition 1.1 of arXiv:2110.13478v3

Blind formalisation, written from the printed paper only.
-/

/-- The sum-of-divisors function `σ n = ∑ d ∣ n, d`. -/
def sigmaSum (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

/-- `e ^ γ`, where `γ` is the Euler–Mascheroni constant. -/
noncomputable def expGamma : ℝ := Real.exp Real.eulerMascheroniConstant

/-- Robin's inequality `σ(n)/n < e^γ log log n`. -/
noncomputable def robinInequality (n : ℕ) : Prop :=
  (sigmaSum n : ℝ) / (n : ℝ) < expGamma * Real.log (Real.log n)

/-- Proposition 1.1 (Robin): the Riemann hypothesis is true if and only if
`σ(n)/n < e^γ log log n` holds for every `n ≥ 5041`. -/
def claim_1 : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 5041 ≤ n → robinInequality n

end Audit.A4637s1
