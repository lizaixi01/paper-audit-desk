import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s14

-- Each row is one of the d candidate vectors. The ambient norm is Euclidean.
noncomputable abbrev T43Point (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

noncomputable def t43Constraint {d : ℕ} (i : Fin d) (U : T43Point d) : ℝ :=
  (∑ k : Fin d, (U (i, k)) ^ 2) - 1

noncomputable def t43Feasible (d : ℕ) : Set (T43Point d) :=
  {U | ∀ i : Fin d, t43Constraint i U = 0}

-- T(u_i,u_i,u_j,u_j) expanded using T = sum_k a_k^{⊗4}.
noncomputable def t43Pair {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d))
    (U : T43Point d) (i j : Fin d) : ℝ :=
  ∑ k : Fin d, (∑ l : Fin d, U (i, l) * a k l) ^ 2 *
    (∑ l : Fin d, U (j, l) * a k l) ^ 2

noncomputable def t43RowSum {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d))
    (U : T43Point d) (i : Fin d) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, t43Pair a U i j

noncomputable def t43Objective {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d))
    (U : T43Point d) : ℝ :=
  ∑ i : Fin d, t43RowSum a U i

noncomputable def t43Minima {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d)) :
    Set (T43Point d) :=
  {U | U ∈ t43Feasible d ∧ IsLocalMinOn (t43Objective a) (t43Feasible d) U}

noncomputable def t43SignedPermutations {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d)) :
    Set (T43Point d) :=
  {U | ∃ σ : Equiv.Perm (Fin d), ∃ s : Fin d → ℝ,
    (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i k, U (i, k) = s i * a (σ i) k}

-- [REPAIR] Use the ordered sum in eq:hardprob. Its multiplier at feasible U is
-- twice the one for the half-scaled objective on lines 2361-2378. Hold it fixed in W.
noncomputable def t43Lagrangian {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d))
    (U W : T43Point d) : ℝ :=
  t43Objective a W - ∑ i : Fin d, (2 * t43RowSum a U i) * t43Constraint i W

noncomputable def t43UnitTangent {d : ℕ} (U V : T43Point d) : Prop :=
  ‖V‖ = 1 ∧ ∀ i : Fin d, (∑ k : Fin d, U (i, k) * V (i, k)) = 0

noncomputable def t43Curvature {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d))
    (U V : T43Point d) : ℝ :=
  fderiv ℝ (fderiv ℝ (t43Lagrangian a U)) U V V

-- [REPAIR] In Definition 29 both points range over the feasible manifold,
-- where Definition 21 defines the tangent space. Use the closed 2δ neighborhood.
noncomputable def t43StrictSaddle {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d))
    (γ ε δ : ℝ) : Prop :=
  Differentiable ℝ (t43Objective a) ∧ Differentiable ℝ (fderiv ℝ (t43Objective a)) ∧
  ∀ U ∈ t43Feasible d,
    -- The operator norm of the scalar differential equals the Euclidean gradient norm.
    ε ≤ ‖fderiv ℝ (t43Lagrangian a U) U‖ ∨
    (∃ V, t43UnitTangent U V ∧ t43Curvature a U V ≤ -γ) ∨
    (∃ X ∈ t43Minima a, ‖U - X‖ ≤ δ ∧
      ∀ W ∈ t43Feasible d, ‖W - X‖ ≤ 2 * δ →
        ∀ V, t43UnitTangent W V → 1 ≤ t43Curvature a W V)

-- [REPAIR] Take d positive as required by (10d)^(-6) on line 2444.
-- Interpret 1/poly(d) uniformly, with positive denominators independent of the basis.
def claim_1 : Prop :=
  ∃ pγ pε pδ : Polynomial ℝ, ∀ d : ℕ, 0 < d →
    0 < pγ.eval (d : ℝ) ∧ 0 < pε.eval (d : ℝ) ∧ 0 < pδ.eval (d : ℝ) ∧
    ∀ a : Fin d → EuclideanSpace ℝ (Fin d), Orthonormal ℝ a →
      (t43Minima a).ncard = 2 ^ d * Nat.factorial d ∧
      t43Minima a = t43SignedPermutations a ∧
      t43StrictSaddle a (pγ.eval (d : ℝ))⁻¹ (pε.eval (d : ℝ))⁻¹ (pδ.eval (d : ℝ))⁻¹

end Audit.A10905s14
