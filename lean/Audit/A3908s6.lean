import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s6

open scoped BigOperators

noncomputable def avgOverData {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

noncomputable def fullLocalGrad {N d : ℕ} {D : Fin N → Type} [∀ k, Fintype (D k)]
    (gradLoss : (k : Fin N) → EuclideanSpace ℝ (Fin d) → D k → EuclideanSpace ℝ (Fin d))
    (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (Fintype.card (D k) : ℝ)⁻¹ • ∑ j : D k, gradLoss k x j

noncomputable def localVar {N d : ℕ} {D : Fin N → Type} [∀ k, Fintype (D k)]
    (gradLoss : (k : Fin N) → EuclideanSpace ℝ (Fin d) → D k → EuclideanSpace ℝ (Fin d))
    (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  avgOverData (fun j : D k => ‖gradLoss k x j - fullLocalGrad gradLoss k x‖ ^ 2)

noncomputable def sampleGrad {N d : ℕ} {D : Fin N → Type} [∀ k, Fintype (D k)]
    (p : Fin N → ℝ)
    (gradLoss : (k : Fin N) → EuclideanSpace ℝ (Fin d) → D k → EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d))
    (ξ : ((k : Fin N) → D k)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, p k • gradLoss k (w k) (ξ k)

noncomputable def fullGlobalGrad {N d : ℕ} {D : Fin N → Type} [∀ k, Fintype (D k)]
    (p : Fin N → ℝ)
    (gradLoss : (k : Fin N) → EuclideanSpace ℝ (Fin d) → D k → EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k : Fin N, p k • fullLocalGrad gradLoss k (w k)

noncomputable def sampleVariance {N d : ℕ} {D : Fin N → Type} [∀ k, Fintype (D k)]
    (p : Fin N → ℝ)
    (gradLoss : (k : Fin N) → EuclideanSpace ℝ (Fin d) → D k → EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  avgOverData (fun ξ : ((k : Fin N) → D k) =>
    ‖sampleGrad p gradLoss w ξ - fullGlobalGrad p gradLoss w‖ ^ 2)

def claim_1 : Prop :=
  ∀ (N d : ℕ) (D : Fin N → Type) [∀ k, Fintype (D k)] [∀ k, Nonempty (D k)]
    (gradLoss : (k : Fin N) → EuclideanSpace ℝ (Fin d) → D k → EuclideanSpace ℝ (Fin d))
    (p σ : Fin N → ℝ),
    0 < N →
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k = 1) →
    ∀ (Ω : Type) [Fintype Ω] (q : Ω → ℝ),
    (∀ ω : Ω, 0 ≤ q ω) →
    (∑ ω : Ω, q ω = 1) →
    ∀ (t : ℕ) (w : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)),
    (∀ k : Fin N, ∑ ω : Ω, q ω * localVar gradLoss k (w t k ω) ≤ σ k ^ 2) →
    (∑ ω : Ω, q ω * sampleVariance p gradLoss (fun k : Fin N => w t k ω)) ≤
      ∑ k : Fin N, p k ^ 2 * σ k ^ 2

end Audit.A3908s6
