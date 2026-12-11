import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1990

def claim_1 : Prop := ∀ values : List ℝ, (∀ x ∈ values, 2 ≤ x) → values.sum ≤ values.prod

end Audit.A1990
