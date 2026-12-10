import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1753

def claim_1 : Prop :=
  ∃ t a b c d e f : ℝ,
    251/200 ≤ t ∧ t ≤ 253/200 ∧ ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0) ∧
    t*a = b+c+d ∧ t*b = a ∧ t*c = a ∧
    t*d = a+e+f ∧ t*e = d+f ∧ t*f = d+e

def claim_2 : Prop :=
  ∃ t a b c d e f g : ℝ,
    235/200 ≤ t ∧ t ≤ 237/200 ∧ ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0) ∧
    t*a = b+c ∧ t*b = a+c+d ∧ t*c = a+b+d ∧
    t*d = b+c+e+f+g ∧ t*e = d ∧ t*f = d ∧ t*g = d

end Audit.A1753
