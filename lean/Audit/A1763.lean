import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Audit.A1763

open scoped BigOperators

abbrev ReleasedPoint := ℝ × ℝ

noncomputable def physicalCost (r s : ReleasedPoint) (t : ℝ) : ℝ :=
  |r.1-s.1|+(t-r.2)+(t-s.2)

noncomputable def planeCost (r s : ReleasedPoint) : ℝ :=
  |r.1-s.1|+|r.2-s.2|

def feasibleTimes {n : Nat} (r s : Fin n → ReleasedPoint) (m : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) : Prop :=
  ∀ i, (r i).2 ≤ t i ∧ (s (m i)).2 ≤ t i

noncomputable def physicalSum {n : Nat} (r s : Fin n → ReleasedPoint)
    (m : Equiv.Perm (Fin n)) (t : Fin n → ℝ) : ℝ :=
  ∑ i, physicalCost (r i) (s (m i)) (t i)

noncomputable def planeSum {n : Nat} (r s : Fin n → ReleasedPoint)
    (m : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, planeCost (r i) (s (m i))

def claim_1 : Prop :=
  ∀ n : Nat, ∀ (r s : Fin n → ReleasedPoint) (m : Equiv.Perm (Fin n)),
    let t := fun i => max (r i).2 (s (m i)).2
    feasibleTimes r s m t ∧ physicalSum r s m t = planeSum r s m ∧
      ∀ t' : Fin n → ℝ, feasibleTimes r s m t' → planeSum r s m ≤ physicalSum r s m t'

end Audit.A1763
