import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6795

/-- Three finite sets form a three-sunflower when they are distinct and their
pairwise intersections coincide. -/
def IsSunflower3 {α : Type} [DecidableEq α] (x y z : Finset α) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∩ y = x ∩ z ∧ x ∩ z = y ∩ z

/-- A family of finite sets is sunflower-free when it contains no three-sunflower. -/
def SunflowerFree3 {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ¬ IsSunflower3 x y z

/-- F_3(n), the size of the largest sunflower-free family of subsets of a set
with n elements. -/
noncomputable def F3 (n : Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (fun F => SunflowerFree3 F)).sup Finset.card

/-- A capset in (ZMod 3)^n: no three distinct elements in arithmetic progression. -/
def IsCapset {n : Nat} (A : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y

/-- The size of the largest capset in (ZMod 3)^n. -/
noncomputable def capsetNum (n : Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n → ZMod 3))).filter
    (fun A => IsCapset A)).sup Finset.card

/-- The capset capacity, the limsup of the n-th roots of the largest capset sizes. -/
noncomputable def capsetCapacity : ℝ :=
  Filter.limsup (fun n : Nat => ((capsetNum n : ℝ)) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- The Erdos-Szemeredi three-sunflower-free capacity. -/
noncomputable def mu3S : ℝ :=
  Filter.limsup (fun n : Nat => ((F3 n : ℝ)) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Theorem 8: the sunflower-free capacity is at most the square root of one
plus the capset capacity. -/
def claim_14 : Prop := mu3S ≤ Real.sqrt (1 + capsetCapacity)

end Audit.A6795
