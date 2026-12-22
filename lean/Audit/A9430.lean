import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9430

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Orthogonal projections and their Euclidean operator-norm distance, equation (4.10).
noncomputable def subspaceDistance {D : ℕ} (U V : Submodule ℝ (Vec D)) : ℝ :=
  ‖U.starProjection - V.starProjection‖

-- Lemma 4.4, arXiv:0706.4138v1.
-- Both subspaces have the printed common dimension d; the projections are
-- Mathlib's actual orthogonal projections, not arbitrary contractive matrices.
def claim_1 : Prop :=
  ∀ (D d p : ℕ) (A : Vec D →L[ℝ] Vec p)
    (U₁ U₂ : Submodule ℝ (Vec D)) (δ : ℝ),
    Module.finrank ℝ U₁ = d → Module.finrank ℝ U₂ = d →
    0 < δ → δ < 1 →
    (∀ x ∈ U₁, (1 - δ) * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ (1 + δ) * ‖x‖) →
    let δ' := δ + (1 + ‖A‖) * subspaceDistance U₁ U₂
    ∀ y ∈ U₂, (1 - δ') * ‖y‖ ≤ ‖A y‖ ∧ ‖A y‖ ≤ (1 + δ') * ‖y‖

theorem prove_claim_1 : claim_1 := by
  intro D d p A U₁ U₂ δ _ _ hδ hδ1 hA
  dsimp only
  intro y hy
  let z := U₁.starProjection y
  let e := (U₁.starProjection - U₂.starProjection) y
  let ρ := subspaceDistance U₁ U₂
  have he : e = z - y := by
    simp only [e, z, sub_apply, U₂.starProjection_eq_self_iff.mpr hy]
  have hz : z ∈ U₁ := U₁.starProjection_apply_mem y
  have hzle : ‖z‖ ≤ ‖y‖ := U₁.norm_starProjection_apply_le y
  have hele : ‖e‖ ≤ ρ * ‖y‖ := (U₁.starProjection - U₂.starProjection).le_opNorm y
  have hAe : ‖A e‖ ≤ ‖A‖ * (ρ * ‖y‖) :=
    (A.le_opNorm e).trans (mul_le_mul_of_nonneg_left hele (norm_nonneg A))
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hlow : ‖y‖ - ρ * ‖y‖ ≤ ‖z‖ := by
    have ht := norm_sub_le z e
    have hze : z - e = y := by rw [he]; abel
    rw [hze] at ht
    linarith
  have hAz : (1 - δ) * ‖z‖ ≤ ‖A z‖ ∧ ‖A z‖ ≤ (1 + δ) * ‖z‖ := hA z hz
  have hAe' : A e = A z - A y := by rw [he, map_sub]
  have htri : ‖A z‖ - ‖A e‖ ≤ ‖A y‖ := by
    have h := norm_sub_le (A y) (-A e)
    have heq : A y - -A e = A z := by rw [hAe']; abel
    rw [heq, norm_neg] at h
    linarith
  have htri' : ‖A y‖ ≤ ‖A z‖ + ‖A e‖ := by
    have h := norm_sub_le (A z) (A e)
    have heq : A z - A e = A y := by rw [hAe']; abel
    rwa [heq] at h
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 1 - δ by linarith)
    have hpos : 0 ≤ δ * (ρ * ‖y‖) := mul_nonneg hδ.le (mul_nonneg hρ (norm_nonneg y))
    change (1 - (δ + (1 + ‖A‖) * ρ)) * ‖y‖ ≤ ‖A y‖
    nlinarith [hAz.1]
  · have hmul := mul_le_mul_of_nonneg_left hzle (show 0 ≤ 1 + δ by linarith)
    change ‖A y‖ ≤ (1 + (δ + (1 + ‖A‖) * ρ)) * ‖y‖
    nlinarith [hAz.2, mul_nonneg hρ (norm_nonneg y)]

end Audit.A9430
