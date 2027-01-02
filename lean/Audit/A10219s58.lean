import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s58

noncomputable def euclideanNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, x i * x i)

def matVec {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n2) ℝ)
    (x : Fin n2 → ℝ) : Fin n1 → ℝ :=
  fun i => ∑ j : Fin n2, A i j * x j

def transposeMatrix {n1 n2 : ℕ} (A : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n2) (Fin n1) ℝ :=
  fun i j => A j i

noncomputable def matrixInner {n1 n2 : ℕ}
    (A B : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ i : Fin n1, ∑ j : Fin n2, A i j * B i j

noncomputable def nuclearNorm {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sInf { t : ℝ |
    ∃ q : ℕ, ∃ a : Fin q → Fin n1 → ℝ, ∃ b : Fin q → Fin n2 → ℝ,
      t = (∑ k : Fin q, euclideanNorm (a k) * euclideanNorm (b k)) ∧
      (∀ i j, A i j = ∑ k : Fin q, a k i * b k j) }

noncomputable def spectralNorm {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sInf { c : ℝ |
    0 ≤ c ∧ ∀ x : Fin n2 → ℝ,
      euclideanNorm (matVec A x) ≤ c * euclideanNorm x }

def orthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) = if k = l then (1 : ℝ) else 0

noncomputable def svdMatrix {n1 n2 r : ℕ}
    (σ : Fin r → ℝ) (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, σ k * u k i * v k j

noncomputable def isNuclearSubgradient {n1 n2 : ℕ}
    (X0 Y : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
    nuclearNorm X ≥ nuclearNorm X0 +
      matrixInner Y (fun i j => X i j - X0 i j)

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ) (X0 Y : Matrix (Fin n1) (Fin n2) ℝ)
    (σ : Fin r → ℝ) (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    (∀ k : Fin r, 0 < σ k) →
    orthonormalFamily u →
    orthonormalFamily v →
    X0 = svdMatrix σ u v →
    (isNuclearSubgradient X0 Y ↔
      ∃ W : Matrix (Fin n1) (Fin n2) ℝ,
        (∀ i j, Y i j = (∑ k : Fin r, u k i * v k j) + W i j) ∧
        (∀ (k : Fin r) (j : Fin n2),
          matVec (transposeMatrix W) (u k) j = 0) ∧
        (∀ (k : Fin r) (i : Fin n1),
          matVec W (v k) i = 0) ∧
        spectralNorm W ≤ 1)

end Audit.A10219s58
