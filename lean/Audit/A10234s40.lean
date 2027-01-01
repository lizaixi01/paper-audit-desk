import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s40

noncomputable def sampleMean {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin p) : ℝ :=
  (∑ k : Fin n, X k i) / (n : ℝ)

noncomputable def centeredEntry {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (k : Fin n) (i : Fin p) : ℝ :=
  X k i - sampleMean X i

noncomputable def sampleCov {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (1 / (n : ℝ)) *
    ∑ k : Fin n, centeredEntry X k i * centeredEntry X k j

noncomputable def affineTransform {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun k j => a j + ∑ i : Fin p, X k i * A i j

noncomputable def mahalanobisSq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (k l : Fin n) : ℝ :=
  ∑ i : Fin p, ∑ j : Fin p,
    (X k i - X l i) * (((sampleCov X)⁻¹) i j) * (X k j - X l j)

noncomputable def standardizedDistance {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (k l : Fin n) : ℝ :=
  Real.sqrt (mahalanobisSq X k l)

noncomputable def rowMeanDistance {n : ℕ} (d : Fin n → Fin n → ℝ)
    (k : Fin n) : ℝ :=
  (∑ l : Fin n, d k l) / (n : ℝ)

noncomputable def colMeanDistance {n : ℕ} (d : Fin n → Fin n → ℝ)
    (l : Fin n) : ℝ :=
  (∑ k : Fin n, d k l) / (n : ℝ)

noncomputable def grandMeanDistance {n : ℕ} (d : Fin n → Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n, d k l) / ((n : ℝ) ^ 2)

noncomputable def doublyCenteredDistance {n : ℕ} (d : Fin n → Fin n → ℝ)
    (k l : Fin n) : ℝ :=
  d k l - rowMeanDistance d k - colMeanDistance d l + grandMeanDistance d

noncomputable def empDistanceCovSq {n : ℕ}
    (d e : Fin n → Fin n → ℝ) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ k : Fin n, ∑ l : Fin n,
      doublyCenteredDistance d k l * doublyCenteredDistance e k l

noncomputable def affineDcorSq {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) : ℝ :=
  empDistanceCovSq (standardizedDistance X) (standardizedDistance Y) /
    Real.sqrt
      (empDistanceCovSq (standardizedDistance X) (standardizedDistance X) *
       empDistanceCovSq (standardizedDistance Y) (standardizedDistance Y))

noncomputable def claim_1 : Prop :=
  ∀ (n p q : ℕ), 0 < n → 0 < p → 0 < q →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ),
  Matrix.det (sampleCov X) ≠ 0 →
  Matrix.det (sampleCov Y) ≠ 0 →
    (∀ (A : Matrix (Fin p) (Fin p) ℝ) (a : Fin p → ℝ),
      Matrix.det A ≠ 0 → ∀ k l : Fin n,
        standardizedDistance X k l =
          standardizedDistance (affineTransform X A a) k l) ∧
    (∀ (B : Matrix (Fin q) (Fin q) ℝ) (b : Fin q → ℝ),
      Matrix.det B ≠ 0 → ∀ k l : Fin n,
        standardizedDistance Y k l =
          standardizedDistance (affineTransform Y B b) k l) ∧
    affineDcorSq X Y =
      empDistanceCovSq (standardizedDistance X) (standardizedDistance Y) /
        Real.sqrt
          (empDistanceCovSq (standardizedDistance X) (standardizedDistance X) *
           empDistanceCovSq (standardizedDistance Y) (standardizedDistance Y))

end Audit.A10234s40
