import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1981

noncomputable def expectedValue (n e : ℝ) : ℝ := e*n^2/2*((1+e)/n)
noncomputable def variance (n e : ℝ) : ℝ := expectedValue n e*(1-(1+e)/n)

def claim_1 : Prop :=
  ∀ n e : ℝ, 0 < n → 0 ≤ e → 1+e ≤ n →
    expectedValue n e = e*(1+e)*n/2 ∧
    variance n e = e*(1+e)*(n-(1+e))/2 ∧
    variance n e / n^2 ≤ (e*(1+e)/2) / n

def claim_2 : Prop :=
  ∀ n e t : ℝ, 0 < t → t^3 = n → 0 ≤ e → 1+e ≤ n →
    variance n e / t^4 ≤ (e*(1+e)/2)/t

end Audit.A1981
