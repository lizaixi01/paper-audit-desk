import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1745

open scoped BigOperators

def edgeQuadratic {n : Nat} (alpha : ℝ) (x : Fin n → ℝ) (edge : Fin n × Fin n) : ℝ :=
  alpha * x edge.1^2 + 2*(1-alpha)*x edge.1*x edge.2 + alpha*x edge.2^2

def graphQuadratic {n : Nat} (edges : Finset (Fin n × Fin n)) (alpha : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ e ∈ edges, edgeQuadratic alpha x e

def claim_1 : Prop :=
  ∀ n : Nat, ∀ edges : Finset (Fin n × Fin n), ∀ alpha : ℝ, ∀ x : Fin n → ℝ,
    (∀ e ∈ edges, e.1 < e.2) → 1/2 < alpha → alpha < 1 →
    ∀ edge ∈ edges,
      graphQuadratic (edges.erase edge) alpha x - graphQuadratic edges alpha x =
        -(2*alpha-1)*(x edge.1^2+x edge.2^2)-(1-alpha)*(x edge.1+x edge.2)^2

end Audit.A1745
