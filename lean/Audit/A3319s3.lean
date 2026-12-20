import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s3

open scoped Classical
abbrev Point := ℝ × ℝ
def general (P : Finset Point) : Prop :=
  ∀ a∈P,∀ b∈P,∀ c∈P,a≠b → b≠c → a≠c → ¬ Collinear ℝ ({a,b,c}:Set Point)
def vertices (P : Finset Point) : Prop :=
  ∀ a∈P,a∉convexHull ℝ (↑(P.erase a):Set Point)
def cup (P : Finset Point) : Prop :=
  vertices P ∧ ∀ a∈P,∃ m : ℝ,∀ b∈P,a.2-m*a.1≤b.2-m*b.1
def cap (P : Finset Point) : Prop :=
  vertices P ∧ ∀ a∈P,∃ m : ℝ,∀ b∈P,b.2-m*b.1≤a.2-m*a.1
def forcing (k l n : ℕ) : Prop :=
  ∀ P : Finset Point,general P → P.card=n →
    (∃ Q⊆P,Q.card=k ∧ cup Q) ∨ (∃ Q⊆P,Q.card=l ∧ cap Q)
noncomputable def cupCap (k l : ℕ) : ℕ := sInf {n | forcing k l n}
def claim_1 : Prop := ∀ k l : ℕ,2≤k → 2≤l → cupCap k l=(k+l-4).choose (k-2)+1

end Audit.A3319s3
