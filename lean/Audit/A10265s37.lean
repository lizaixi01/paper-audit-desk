import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s37

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def gaussMatrix (n : ℕ) : MeasureTheory.Measure (Fin n × Fin n → ℝ) :=
  MeasureTheory.Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 ((n : NNReal)⁻¹))

def vNormSq (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i * v i

def quad (n : ℕ) (v : Fin n → ℝ) (w : Fin n × Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (∑ j : Fin n, w (i, j) * v j) ^ 2

def quadTranspose (n : ℕ) (v : Fin n → ℝ) (w : Fin n × Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (∑ j : Fin n, w (j, i) * v j) ^ 2

def claim_1 : Prop :=
  (∀ (m : ℕ) (v : Fin (m + 1) → ℝ),
    (∫ w, quad (m + 1) v w ∂(gaussMatrix (m + 1))) = vNormSq (m + 1) v ∧
    (∫ w, quadTranspose (m + 1) v w ∂(gaussMatrix (m + 1))) = vNormSq (m + 1) v) ∧
  (∀ (ε : ℝ), 0 < ε →
    ∀ (v : (m : ℕ) → Fin (m + 1) → ℝ),
      (∀ m : ℕ, vNormSq (m + 1) (v m) ≠ 0) →
        Tendsto
          (fun m : ℕ =>
            (gaussMatrix (m + 1))
              {w : Fin (m + 1) × Fin (m + 1) → ℝ |
                |quad (m + 1) (v m) w - vNormSq (m + 1) (v m)| ≥
                  ε * vNormSq (m + 1) (v m)})
          atTop (𝓝 (0 : ENNReal))) ∧
  (∀ (ε : ℝ), 0 < ε →
    ∀ (v : (m : ℕ) → Fin (m + 1) → ℝ),
      (∀ m : ℕ, vNormSq (m + 1) (v m) ≠ 0) →
        Tendsto
          (fun m : ℕ =>
            (gaussMatrix (m + 1))
              {w : Fin (m + 1) × Fin (m + 1) → ℝ |
                |quadTranspose (m + 1) (v m) w - vNormSq (m + 1) (v m)| ≥
                  ε * vNormSq (m + 1) (v m)})
          atTop (𝓝 (0 : ENNReal)))

end Audit.A10265s37
