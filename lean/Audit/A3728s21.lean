import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s21

open scoped Classical

noncomputable def deviceExpectation {N : ℕ} (p : Fin N → ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ k, p k * g k

noncomputable def globalObjective {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k, p k * F k w

noncomputable def globalGradient {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (globalObjective F p) w

noncomputable def localGradient {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin N)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (F k) w

noncomputable def meanLocalGradientNormSq {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deviceExpectation p (fun k => ‖localGradient F k w‖ ^ 2)

noncomputable def globalGradientNormSq {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖globalGradient F p w‖ ^ 2

noncomputable def localDissimilarity {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if meanLocalGradientNormSq F p w = globalGradientNormSq F p w then 1
  else if globalGradientNormSq F p w = 0 then 0
  else Real.sqrt (meanLocalGradientNormSq F p w / globalGradientNormSq F p w)

noncomputable def varianceAt {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deviceExpectation p (fun k => ‖localGradient F k w - globalGradient F p w‖ ^ 2)

def DeviceWeights {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1

def DifferentiableAtAll {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  DifferentiableAt ℝ (globalObjective F p) w ∧
    ∀ k, DifferentiableAt ℝ (F k) w

def BoundedDissimilarity {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (epsilon : ℝ) : Prop :=
  0 < epsilon ∧
    ∃ B_epsilon : ℝ,
      ∀ w : EuclideanSpace ℝ (Fin d),
        DifferentiableAtAll F p w →
        epsilon < globalGradientNormSq F p w →
        localDissimilarity F p w ≤ B_epsilon

def BoundedVariance {N d : ℕ}
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (p : Fin N → ℝ)
    (sigma : ℝ) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d),
    DifferentiableAtAll F p w →
    varianceAt F p w ≤ sigma ^ 2

def claim_1 : Prop :=
  ∀ (N d : ℕ)
    (F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : Fin N → ℝ)
    (epsilon sigma : ℝ),
    DeviceWeights p →
    BoundedDissimilarity F p epsilon →
    BoundedVariance F p sigma →
    ∃ B_epsilon : ℝ,
      (∀ w : EuclideanSpace ℝ (Fin d),
        DifferentiableAtAll F p w →
        epsilon < globalGradientNormSq F p w →
        localDissimilarity F p w ≤ B_epsilon) ∧
      B_epsilon ≤ Real.sqrt (1 + sigma ^ 2 / epsilon)

end Audit.A3728s21
