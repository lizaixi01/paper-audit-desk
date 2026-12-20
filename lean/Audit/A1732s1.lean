import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1732s1

open scoped BigOperators

def isEigen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a r : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, r*x i = a*(G.degree i : ℝ)*x i + (1-a)*∑ j ∈ G.neighborFinset i, x j
def maxEigen {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a r : ℝ) : Prop :=
  IsGreatest {r' | isEigen G a r'} r
def claim_1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (a r : ℝ),
  G.IsTree → (∀ v, G.degree v ≤ D) → (∃ v, G.degree v = D) → 2 ≤ D →
  0 ≤ a → a ≤ 1 → maxEigen G a r → r < a*(D:ℝ)+2*(1-a)*Real.sqrt ((D:ℝ)-1)

end Audit.A1732s1
