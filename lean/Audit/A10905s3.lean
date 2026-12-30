import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s3

-- [REPAIR] Appendix B.1, lines 1622-1653, refers these second-order
-- statements to Nocedal and Wright (1999). We use the regularity convention
-- at the start of their Section 12.4, p. 342, for Theorems 12.5 and 12.6:
-- the objective and each equality constraint are C². We only require this
-- on an open neighborhood of w. The paper does not repeat this condition
-- in the individual statements. Mere pointwise partials are insufficient.
-- We take the Hessian of the Lagrangian with its multiplier held fixed.
-- The real differential represents the gradient by Euclidean duality.
def claim_1 : Prop :=
  ∀ (d m : ℕ),
    let E := EuclideanSpace ℝ (Fin d)
    ∀ (f : E → ℝ) (c : Fin m → E → ℝ) (w : E),
      (∃ U : Set E, IsOpen U ∧ w ∈ U ∧ ContDiffOn ℝ 2 f U ∧
        ∀ i, ContDiffOn ℝ 2 (c i) U) →
      let feasible := fun x : E => ∀ i, c i x = 0
      let tangent := fun v : E => ∀ i, fderiv ℝ (c i) w v = 0
      feasible w →
      (∃ r : ℝ, 0 < r ∧ ∀ x : E, feasible x → ‖x - w‖ < r → f w ≤ f x) →
      LinearIndependent ℝ (fun i => fderiv ℝ (c i) w) →
      ∀ μ : Fin m → ℝ,
        let L := fun x : E => f x - ∑ i, μ i * c i x
        HasFDerivAt L (0 : E →L[ℝ] ℝ) w →
        ∀ v : E, tangent v → 0 ≤ fderiv ℝ (fderiv ℝ L) w v v

end Audit.A10905s3
