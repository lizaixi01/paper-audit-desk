import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1944

noncomputable def coordinateSum {n : Nat} (x : Fin n → ℝ) : ℝ := ∑ i, x i

def claim_1 : Prop :=
  ∀ (n : Nat) (x : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    Nat.floor (coordinateSum x) < n

def twoCoordinateMatches (a b : Fin 2) : Nat :=
  (([(b.val,2),(a.val,2)] : List (Nat × Nat)).filter (fun p => p.1 == p.2)).length

def claim_2 : Prop := ∃ a b : Fin 2, 2 ≤ 3 * twoCoordinateMatches a b

def claim_3 : Prop :=
  ∀ (n : Nat) (x : Fin n → ℝ), 0 < n → (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
    ∃ k : Nat, k < n ∧ (∀ i, |coordinateSum x - x i - k| ≤ 1)

end Audit.A1944
