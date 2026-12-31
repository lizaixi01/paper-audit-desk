import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s71

noncomputable def standardGaussianDensity (z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2)

noncomputable def layerVariance (N : ℕ) (x : ℕ → Fin N → ℝ) (l : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (x l i) ^ 2

def saturating (φ : ℝ → ℝ) : Prop :=
  ∃ Lp Lm : ℝ,
    Filter.Tendsto φ Filter.atTop (nhds Lp) ∧
    Filter.Tendsto φ Filter.atBot (nhds Lm)

def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N →
  ∀ (g : ℝ) (φ : ℝ → ℝ),
    saturating φ →
    (∀ t : ℝ, φ (-t) = -φ t) →
  ∀ (x : ℕ → Fin N → ℝ) (l : ℕ) (W : Fin N → Fin N → ℝ),
    (∀ i j : Fin N,
      ∑ k : Fin N, W k i * W k j = if i = j then (1 : ℝ) else 0) →
    (∀ i : Fin N,
      x (l + 1) i = ∑ j : Fin N, g * W i j * φ (x l j)) →
    ((1 / (N : ℝ)) * ∑ i : Fin N, (φ (x l i)) ^ 2 =
      ∫ z : ℝ,
        (φ (Real.sqrt (layerVariance N x l) * z)) ^ 2 *
          standardGaussianDensity z) →
    layerVariance N x (l + 1) =
      g ^ 2 * ∫ z : ℝ,
        (φ (Real.sqrt (layerVariance N x l) * z)) ^ 2 *
          standardGaussianDensity z

end Audit.A10265s71
