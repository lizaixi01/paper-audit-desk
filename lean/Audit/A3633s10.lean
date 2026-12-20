import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3633s10

open MeasureTheory ProbabilityTheory
open scoped BigOperators

def cdp {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) (mu tau : ℝ) : Prop :=
  Integrable (llr P Q) P ∧ (∫ x, llr P Q x ∂P) ≤ mu ∧
    HasSubgaussianMGF (fun x => llr P Q x - ∫ y, llr P Q y ∂P) (‖tau‖₊^2) P
def claim_1 : Prop := ∀ (U : Type) [DecidableEq U] (n s : ℕ) (f : (Fin n → U) → ℝ) (sensitivity sigma : ℝ),
  0 ≤ sensitivity → 0 < sigma →
  (∀ x y : Fin n → U, hammingDist x y=1 → |f x-f y| ≤ sensitivity) →
  ∀ x y : Fin n → U, hammingDist x y ≤ s →
  cdp (gaussianReal (f x) ⟨sigma^2,sq_nonneg sigma⟩) (gaussianReal (f y) ⟨sigma^2,sq_nonneg sigma⟩)
    (((s:ℝ)*sensitivity/sigma)^2/2) ((s:ℝ)*sensitivity)

end Audit.A3633s10
