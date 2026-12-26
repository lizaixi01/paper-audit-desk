import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9430s1

noncomputable def frobNorm {D : ℕ} (X : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖X‖

noncomputable def opNormMap {D p : ℕ}
    (A : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖A‖

noncomputable def projOn {D : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin D))) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  Submodule.starProjection U

noncomputable def projDist {D : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin D))) : ℝ :=
  ‖projOn U - projOn V‖

def claim_1 : Prop :=
  ∀ (D d p : ℕ)
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin D)))
    (A : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (δ : ℝ),
    Module.finrank ℝ U₁ = d →
    Module.finrank ℝ U₂ = d →
    0 < δ →
    δ < 1 →
    (∀ X : EuclideanSpace ℝ (Fin D), X ∈ U₁ →
      (1 - δ) * frobNorm X ≤ ‖A X‖ ∧
      ‖A X‖ ≤ (1 + δ) * frobNorm X) →
    ∀ Y : EuclideanSpace ℝ (Fin D), Y ∈ U₂ →
      let δ' : ℝ := δ + (1 + opNormMap A) * projDist U₁ U₂
      (1 - δ') * frobNorm Y ≤ ‖A Y‖ ∧
      ‖A Y‖ ≤ (1 + δ') * frobNorm Y

end Audit.A9430s1
