import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1732

open scoped BigOperators

def alphaEigenvalue {n : Nat} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj]
    (alpha lambda : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ u, lambda * x u =
    alpha * (g.degree u : ℝ) * x u + (1-alpha) * ∑ v ∈ g.neighborFinset u, x v

def alphaTop {n : Nat} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj]
    (alpha lambda : ℝ) : Prop :=
  alphaEigenvalue g alpha lambda ∧ ∀ mu : ℝ, alphaEigenvalue g alpha mu → mu ≤ lambda

def claim_1 : Prop :=
  ∀ (n : Nat) (g : SimpleGraph (Fin n)) [DecidableRel g.Adj] (d : Nat) (alpha lambda : ℝ),
    g.IsTree → (∀ u, g.degree u ≤ d) → (∃ u, g.degree u = d) →
    2 ≤ d → 0 ≤ alpha → alpha ≤ 1 → alphaTop g alpha lambda →
    lambda < alpha * (d : ℝ) + 2 * (1-alpha) * Real.sqrt ((d : ℝ)-1)

def claim_2 : Prop :=
  ∀ (a b c t : ℝ), 0 < a → 0 < b →
    let bound := a*b*c^2/(a+b)
    bound ≤ a*t^2 + b*(t-c)^2 ∧
      (a*t^2 + b*(t-c)^2 = bound ↔ t = b*c/(a+b))

end Audit.A1732
