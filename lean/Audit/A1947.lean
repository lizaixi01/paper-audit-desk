import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1947

def vertexLoad {n : Nat} (edges : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ e ∈ edges, if i ∈ e then w e else 0

def claim_1 : Prop :=
  ∀ (n k : Nat) (edges : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) (a : ℝ) (x : Fin n → ℝ),
    0 < a → (∀ i, x i ≤ a) → a + (∑ i, x i) = 0 →
    (∀ e ∈ edges, e.card = k ∧ 0 ≤ w e ∧ (∑ i ∈ e, x i) < -a) →
    (∀ i, vertexLoad edges w i ≤ 1) →
    (∑ e ∈ edges, w e) ≤ (n+1)/(k+1)

end Audit.A1947
