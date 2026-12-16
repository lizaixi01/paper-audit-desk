import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s6

open MeasureTheory

/-- Theorem 4.3 uses the two strict sign regions of the same nonzero polynomial. -/
def claim_1 : Prop :=
  ∀ (n d : ℕ), 0 < n → 1 ≤ d →
    ∀ U : Fin (Nat.choose (n + d) n - 1) → Set (Fin n → ℝ),
      (∀ i, IsOpen (U i) ∧ volume (U i) < ⊤) →
      ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ p.totalDegree ≤ d ∧
        ∀ i, volume (U i ∩ {x | MvPolynomial.eval x p < 0}) = volume (U i) / 2 ∧
             volume (U i ∩ {x | 0 < MvPolynomial.eval x p}) = volume (U i) / 2

end Audit.A4888s6
