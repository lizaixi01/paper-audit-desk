import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s28

open scoped BigOperators

noncomputable def sampleMean {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, v i) / (n : ℝ)

noncomputable def sampleScale {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i - sampleMean v) ^ 2)

noncomputable def sampleStd {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  sampleScale v / Real.sqrt ((n : ℝ) - 1)

noncomputable def sampleCorr {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (u i - sampleMean u) * (v i - sampleMean v)) /
    (sampleScale u * sampleScale v)

noncomputable def omega {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  Matrix.mulVec (Matrix.transpose X) y

noncomputable def columnStandardized {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  1 < n ∧ ∀ j : Fin p,
    sampleMean (fun i : Fin n => X i j) = 0 ∧
    sampleStd (fun i : Fin n => X i j) = 1

noncomputable def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
    columnStandardized X →
      omega X y = fun j : Fin p =>
        ((n : ℝ) - 1) * sampleStd y *
          sampleCorr (fun i : Fin n => X i j) y

end Audit.A10236s28
