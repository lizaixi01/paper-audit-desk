import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s12

open scoped Classical

-- All lengths below are Euclidean, including the distance used for local optimality.

noncomputable def length₂ {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, (x i) ^ 2)

noncomputable def feasible {d : ℕ} (x : Fin d → ℝ) : Prop :=
  (∑ i, (x i) ^ 2) = 1

noncomputable def fourthSum {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i, (x i) ^ 4

noncomputable def objective {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  -fourthSum x

noncomputable def localMinimum {d : ℕ} (z : Fin d → ℝ) : Prop :=
  feasible z ∧
    ∃ r : ℝ, 0 < r ∧
      ∀ y : Fin d → ℝ, feasible y → length₂ (y - z) < r → objective z ≤ objective y

-- Line 2195. The preceding line has the opposite sign, immaterial to the norm.
noncomputable def chi {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => 4 * ((x i) ^ 2 - fourthSum x) * x i

noncomputable def largeCoordinates {d : ℕ} (x : Fin d → ℝ) (threshold : ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => threshold < |x i|)

noncomputable def tangentAt {d : ℕ} (y v : Fin d → ℝ) : Prop :=
  (∑ i, y i * v i) = 0

-- The diagonal quadratic form from line 2204, evaluated at y in direction v.
noncomputable def hessianForm {d : ℕ} (y v : Fin d → ℝ) : ℝ :=
  ∑ i, (-12 * (y i) ^ 2 + 4 * fourthSum y) * (v i) ^ 2

def claim_1 : Prop :=
  ∀ d : ℕ,
    -- [REPAIR] Positive dimension is implicit in (160). There are no feasible vectors when d is zero.
    0 < d →
    let ε₀ : ℝ := 1 / (10 * (d : ℝ)) ^ 4
    let ε : ℝ := 4 * ε₀ ^ 2
    let δ : ℝ := 2 * (d : ℝ) * ε₀
    -- [REPAIR] Make the sphere constraint on x explicit, as used at line 2283.
    ∀ x : Fin d → ℝ, feasible x → length₂ (chi x) ≤ ε →
      (largeCoordinates x ε₀).card = 1 →
      ∃ z : Fin d → ℝ, localMinimum z ∧ length₂ (x - z) ≤ δ ∧
        -- [REPAIR] Restrict x' to feasible points, where the paper defines T(x') (line 1418).
        ∀ x' : Fin d → ℝ, feasible x' → length₂ (x' - z) ≤ 2 * δ →
          ∀ v : Fin d → ℝ, tangentAt x' v → length₂ v = 1 → 3 ≤ hessianForm x' v

end Audit.A10905s12
