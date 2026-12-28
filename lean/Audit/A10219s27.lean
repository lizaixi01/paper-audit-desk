import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s27

open scoped BigOperators
open scoped Classical

noncomputable def samplingP (n m : ℕ) : ℝ :=
  (m : ℝ) / ((n : ℝ) ^ 2)

noncomputable def matrixMaxAbs {n : ℕ} (H : Fin n → Fin n → ℝ) : ℝ :=
  ⨆ (a : Fin n), ⨆ (b : Fin n), |H a b|

noncomputable def bernoulliMass {n : ℕ} (p : ℝ) (δ : Fin n × Fin n → Bool) : ℝ :=
  ∏ ω : Fin n × Fin n, if δ ω then p else 1 - p

noncomputable def centeredIndicator {n : ℕ} (p : ℝ)
    (δ : Fin n × Fin n → Bool) (ω : Fin n × Fin n) : ℝ :=
  (if δ ω then (1 : ℝ) else 0) - p

noncomputable def sEntry (n r : ℕ) (p : ℝ)
    (H : Fin n → Fin n → ℝ) (v : Fin r → Fin n → ℝ)
    (δ : Fin n × Fin n → Bool) (i : Fin n) (j : Fin r) : ℝ :=
  p⁻¹ * ∑ a : Fin n, ∑ b : Fin n,
    centeredIndicator p δ (a, b) * H a b *
      (if a = i then v j b else 0)

noncomputable def exceptionalEvent (n r : ℕ) (μ0 p : ℝ)
    (H : Fin n → Fin n → ℝ) (v : Fin r → Fin n → ℝ)
    (δ : Fin n × Fin n → Bool) : Prop :=
  ∃ i : Fin n, ∃ j : Fin r,
    Real.sqrt (μ0 / (n : ℝ)) ≤ |sEntry n r p H v δ i j|

noncomputable def eventProbability (n r : ℕ) (μ0 p : ℝ)
    (H : Fin n → Fin n → ℝ) (v : Fin r → Fin n → ℝ) : ℝ :=
  ∑ δ : (Fin n × Fin n → Bool),
    if exceptionalEvent n r μ0 p H v δ then bernoulliMass p δ else 0

def claim_1 : Prop :=
  ∀ (n r m : ℕ) (μ0 : ℝ) (H : Fin n → Fin n → ℝ) (v : Fin r → Fin n → ℝ),
    0 < n →
    0 < r →
    r ≤ n →
    0 < m →
    m ≤ n ^ 2 →
    0 < μ0 →
    (∀ j k : Fin r, (∑ i : Fin n, v j i * v k i) = if j = k then 1 else 0) →
    (∀ i : Fin n, ((n : ℝ) / (r : ℝ)) * (∑ j : Fin r, (v j i) ^ 2) ≤ μ0) →
    ∀ lam : ℝ, 0 < lam →
      eventProbability n r μ0 (samplingP n m) H v ≤
        (2 : ℝ) * (n : ℝ) ^ 2 *
          Real.exp
            (- (1 / (((2 : ℝ) * (n : ℝ)) / (μ0 * samplingP n m) *
                (matrixMaxAbs H) ^ 2 +
              ((2 : ℝ) / (3 * samplingP n m)) * Real.sqrt (r : ℝ) *
                matrixMaxAbs H)))

end Audit.A10219s27
