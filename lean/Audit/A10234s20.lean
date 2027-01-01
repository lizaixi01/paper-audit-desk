import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s20

noncomputable def euclidNorm {p : ℕ} (x : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin p, x i ^ 2)

noncomputable def aEntry {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k l : Fin n) : ℝ :=
  euclidNorm (X k - X l)

noncomputable def aRowMean {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * (∑ l : Fin n, aEntry X k l)

noncomputable def aColMean {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * (∑ k : Fin n, aEntry X k l)

noncomputable def aGrandMean {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * (∑ k : Fin n, ∑ l : Fin n, aEntry X k l)

noncomputable def centeredDist {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k l : Fin n) : ℝ :=
  aEntry X k l - aRowMean X k - aColMean X l + aGrandMean X

noncomputable def empDistCovSq {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) * (∑ k : Fin n, ∑ l : Fin n, centeredDist X k l * centeredDist Y k l)

noncomputable def empDistCov {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) : ℝ :=
  Real.sqrt (empDistCovSq X Y)

noncomputable def empDistCovSingle {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  empDistCov X X

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p → ∀ (X : Matrix (Fin n) (Fin p) ℝ),
    empDistCovSingle X = 0 ↔ ∀ (k l : Fin n), X k = X l

end Audit.A10234s20
