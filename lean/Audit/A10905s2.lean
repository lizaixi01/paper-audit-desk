import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.LocalExtr

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s2

/-- Theorem 22, arXiv:1503.02101v1. First-order necessary conditions for (77). -/
def claim_1 : Prop :=
  ∀ (d m : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)),
    let W := {x | ∀ i, c i x = 0}
    w ∈ W →
    IsLocalMinOn f W w →
    ContDiff ℝ 1 f →
    (∀ i, ContDiff ℝ 1 (c i)) →
    LinearIndependent ℝ (fun i => gradient (c i) w) →
    ∃ lam : Fin m → ℝ,
      gradient (fun x => f x - ∑ i, lam i * c i x) w = 0 ∧
      ∀ i, c i w = 0

end Audit.A10905s2
