import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s5

open MeasureTheory

/-- An affine hyperplane has a nonzero normal. The offset is unrestricted. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ U : Fin n → Set (Fin n → ℝ),
    (∀ i, IsOpen (U i)) → (∀ i, volume (U i) < ⊤) →
    ∃ (w : Fin n → ℝ) (b : ℝ), w ≠ 0 ∧
      ∀ i, volume (U i ∩ {x | (∑ j, w j * x j) < b}) = volume (U i) / 2 ∧
           volume (U i ∩ {x | b < (∑ j, w j * x j)}) = volume (U i) / 2

end Audit.A4888s5
