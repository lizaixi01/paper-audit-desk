import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s12

open scoped Classical
open scoped BigOperators

noncomputable def sampleWeight {N : ℕ} (n : Fin N → ℕ) (k : Fin N) : ℝ :=
  (n k : ℝ) / (∑ j : Fin N, (n j : ℝ))

noncomputable def globalObjective {N d : ℕ} (n : Fin N → ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ∑ k : Fin N, sampleWeight n k * F k w

noncomputable def expectedLocalGradientSq {N d : ℕ} (n : Fin N → ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin N, sampleWeight n k * ‖gradient (F k) w‖ ^ 2

noncomputable def globalGradientSq {N d : ℕ} (n : Fin N → ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖gradient (globalObjective n F) w‖ ^ 2

def dissimilarityDefined {N d : ℕ} (n : Fin N → ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  expectedLocalGradientSq n F w = globalGradientSq n F w ∨
    ‖gradient (globalObjective n F) w‖ ≠ 0

noncomputable def localDissimilarity {N d : ℕ} (n : Fin N → ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : {w : EuclideanSpace ℝ (Fin d) // dissimilarityDefined n F w}) : ℝ :=
  if expectedLocalGradientSq n F w.1 = globalGradientSq n F w.1 then
    1
  else
    Real.sqrt (expectedLocalGradientSq n F w.1 / globalGradientSq n F w.1)

def claim_1 : Prop :=
  ∀ (N d : ℕ) (n : Fin N → ℕ),
    0 < (∑ k : Fin N, n k) →
    ∀ (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
      (w : {w : EuclideanSpace ℝ (Fin d) // dissimilarityDefined n F w}),
      (∀ k : Fin N, DifferentiableAt ℝ (F k) w.1) →
      1 ≤ localDissimilarity n F w

end Audit.A3728s12
