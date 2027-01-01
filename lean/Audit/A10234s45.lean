import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s45

noncomputable def sampleMean {n : ℕ} {ι : Type*} (Z : Fin n → ι → ℝ) (i : ι) : ℝ :=
  (Finset.sum (Finset.univ : Finset (Fin n)) (fun k => Z k i)) / (n : ℝ)

noncomputable def sampleCov {n : ℕ} {ι : Type*} (Z : Fin n → ι → ℝ) :
    Matrix ι ι ℝ :=
  fun i j =>
    (Finset.sum (Finset.univ : Finset (Fin n))
      (fun k => (Z k i - sampleMean Z i) * (Z k j - sampleMean Z j))) /
      (n : ℝ)

noncomputable def sampleCrossCov {n : ℕ} {ι κ : Type*}
    (X : Fin n → ι → ℝ) (Y : Fin n → κ → ℝ) :
    Matrix ι κ ℝ :=
  fun i j =>
    (Finset.sum (Finset.univ : Finset (Fin n))
      (fun k => (X k i - sampleMean X i) * (Y k j - sampleMean Y j))) /
      (n : ℝ)

def pairedSample {n p q : ℕ}
    (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) :
    Fin n → (Fin p ⊕ Fin q) → ℝ :=
  fun k z =>
    match z with
    | Sum.inl i => X k i
    | Sum.inr j => Y k j

def claim_1 : Prop :=
  ∀ (n p q : ℕ), 0 < n → 0 < p → 0 < q →
    ∀ (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ),
      Matrix.det (sampleCov X) ≠ 0 →
      Matrix.det (sampleCov Y) ≠ 0 →
      Matrix.det (sampleCov (pairedSample X Y)) /
          (Matrix.det (sampleCov X) * Matrix.det (sampleCov Y)) =
        Matrix.det (sampleCov Y -
          Matrix.transpose (sampleCrossCov X Y) *
            (sampleCov X)⁻¹ * sampleCrossCov X Y) /
          Matrix.det (sampleCov Y)

end Audit.A10234s45
