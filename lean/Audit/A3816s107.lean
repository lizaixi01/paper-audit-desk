import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s107

open scoped BigOperators

def singularDistances {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V ≃L[ℂ] V) : Set ℝ :=
  {d | ∃ B : V →L[ℂ] V, ¬ Function.Injective B ∧ d = ‖A.toContinuousLinearMap-B‖}
def claim_1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (A : V ≃L[ℂ] V),
    ∃ d, IsLeast (singularDistances A) d ∧
      d/‖A.toContinuousLinearMap‖ = (‖A.toContinuousLinearMap‖*‖A.symm.toContinuousLinearMap‖)⁻¹

end Audit.A3816s107
