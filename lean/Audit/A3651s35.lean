import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s35

noncomputable def larsResidualDistance {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖v‖

noncomputable def larsRatio {n : ℕ}
    (prev curr ols stepDir : EuclideanSpace ℝ (Fin n))
    (stepSize olsSize : ℝ) : Prop :=
  curr - prev = (stepSize / olsSize) • (ols - prev) ∧
  ‖stepDir‖ = 1 ∧
  ols - prev = olsSize • stepDir ∧
  0 < stepSize ∧ stepSize < olsSize ∧
  ‖curr - prev‖ < ‖ols - prev‖

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : 0 < m)
    (prev curr ols : EuclideanSpace ℝ (Fin n))
    (direction : EuclideanSpace ℝ (Fin n))
    (stepSize olsSize maxCorr angleFactor : ℝ),
    larsRatio prev curr ols direction stepSize olsSize →
    (∀ (k : ℕ), 1 ≤ k → k < m →
      ∃ (p c o : EuclideanSpace ℝ (Fin n))
        (u : EuclideanSpace ℝ (Fin n)) (g b C A : ℝ),
        c - p = g • u ∧
        o - p = b • u ∧
        b = C / A ∧
        g < b ∧
        ‖c - p‖ < ‖o - p‖) ∧
    (ols - prev = olsSize • direction →
      stepSize = olsSize →
      stepSize = maxCorr / angleFactor →
      curr = ols)

end Audit.A3651s35
