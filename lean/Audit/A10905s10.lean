import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s10

open scoped BigOperators

variable {d : ℕ}

noncomputable def fourth (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 4

def onSphere (x : Fin d → ℝ) : Prop := (∑ i, x i ^ 2) = 1

noncomputable def sep (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i - y i) ^ 2)

def constrainedMin (x : Fin d → ℝ) : Prop :=
  onSphere x ∧ ∃ r : ℝ, 0 < r ∧ ∀ y, onSphere y → sep x y < r → -fourth x ≤ -fourth y

def component (x : Fin d → ℝ) : Prop :=
  ∃ i : Fin d, (x i = 1 ∨ x i = -1) ∧ ∀ j : Fin d, j ≠ i → x j = 0

def unitDir (x v : Fin d → ℝ) : Prop :=
  onSphere v ∧ (∑ i, x i * v i) = 0

noncomputable def chiSize (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (4 * ((x i ^ 2 - fourth x) * x i)) ^ 2)

noncomputable def curvature (x v : Fin d → ℝ) : ℝ :=
  ∑ i, (-12 * x i ^ 2 + 4 * fourth x) * v i ^ 2

def saddle (d : ℕ) (a g e r : ℝ) : Prop :=
  ∀ x : Fin d → ℝ, onSphere x →
    e ≤ chiSize x ∨ (∃ v, unitDir x v ∧ curvature x v ≤ -g) ∨
      ∃ z, constrainedMin z ∧ sep x z ≤ r ∧
        ∀ y, onSphere y → sep y z ≤ 2 * r → ∀ v, unitDir y v → a ≤ curvature y v

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ x : Fin d → ℝ, constrainedMin x ↔ component x) ∧
    let e₀ : ℝ := 1 / (10 * (d : ℝ)) ^ 4
    saddle d 3 (7 / (d : ℝ)) (4 * e₀ ^ 2) (2 * d * e₀)

end Audit.A10905s10
