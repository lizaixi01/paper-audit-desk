import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s65

noncomputable def matrixCompletionEuclideanNorm {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (a i) ^ 2)

noncomputable def matrixCompletionNormalize {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ :=
  (matrixCompletionEuclideanNorm a)⁻¹ • a

def matrixCompletionRankOne {n1 n2 : ℕ}
    (a : Fin n1 → ℝ) (b : Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => a i * b j

def matrixCompletionMask {n1 n2 : ℕ}
    (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if (i, j) ∈ Ω then X i j else 0

def matrixCompletionInner {n1 n2 : ℕ}
    (X Y : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ i : Fin n1, ∑ j : Fin n2, X i j * Y i j

noncomputable def matrixCompletionT {n1 n2 : ℕ}
    (u : Fin n1 → ℝ) (v : Fin n2 → ℝ) :
    Submodule ℝ (Matrix (Fin n1) (Fin n2) ℝ) :=
  Submodule.span ℝ
    (Set.range (fun w : Fin n2 → ℝ => matrixCompletionRankOne u w) ∪
      Set.range (fun z : Fin n1 → ℝ => matrixCompletionRankOne z v))

def matrixCompletionCompleteCollection {n1 n2 : ℕ}
    (Ω : Finset (Fin n1 × Fin n2)) : Prop :=
  (∀ i : Fin n1, ∃ j : Fin n2, (i, j) ∈ Ω) ∧
    (∀ j : Fin n2, ∃ i : Fin n1, (i, j) ∈ Ω)

def matrixCompletionInvertibleOnT {n1 n2 : ℕ}
    (Ω : Finset (Fin n1 × Fin n2))
    (T : Submodule ℝ (Matrix (Fin n1) (Fin n2) ℝ)) : Prop :=
  ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
    X ∈ T →
      (∀ Y : Matrix (Fin n1) (Fin n2) ℝ,
        Y ∈ T → matrixCompletionInner (matrixCompletionMask Ω X) Y = 0) →
      X = 0

def claim_1 : Prop :=
  ∀ (n1 n2 : ℕ) (x : Fin n1 → ℝ) (y : Fin n2 → ℝ),
    x ≠ 0 → y ≠ 0 →
      ∀ Ω : Finset (Fin n1 × Fin n2),
        matrixCompletionInvertibleOnT Ω
          (matrixCompletionT
            (matrixCompletionNormalize x)
            (matrixCompletionNormalize y)) →
        matrixCompletionCompleteCollection Ω

end Audit.A10219s65
