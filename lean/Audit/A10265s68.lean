import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s68

def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

def rankLe (k m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (L : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin n) ℝ), M = L * R

def IsBestRankApprox (k m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  rankLe k m n X ∧
    ∀ Y : Matrix (Fin m) (Fin n) ℝ,
      rankLe k m n Y → frobSq (M - X) ≤ frobSq (M - Y)

def sigma11 (n1 p : ℕ) (x : Fin p → Fin n1 → ℝ) :
    Matrix (Fin n1) (Fin n1) ℝ :=
  fun i j => ∑ mu : Fin p, x mu i * x mu j

def sigma31 (n3 n1 p : ℕ) (x : Fin p → Fin n1 → ℝ)
    (y : Fin p → Fin n3 → ℝ) :
    Matrix (Fin n3) (Fin n1) ℝ :=
  fun i j => ∑ mu : Fin p, y mu i * x mu j

def trainingError (n1 n2 n3 p : ℕ)
    (x : Fin p → Fin n1 → ℝ) (y : Fin p → Fin n3 → ℝ)
    (A : Matrix (Fin n2) (Fin n1) ℝ) (B : Matrix (Fin n3) (Fin n2) ℝ) : ℝ :=
  ∑ mu : Fin p, ∑ i : Fin n3,
    (y mu i - ∑ h : Fin n2, B i h * (∑ j : Fin n1, A h j * x mu j)) ^ 2

def IsOrth {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose U * U = (1 : Matrix (Fin n) (Fin n) ℝ)

def IsDiag {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → D i j = 0

def diagRect (n3 n1 : ℕ) (s : Fin n1 → ℝ) :
    Matrix (Fin n3) (Fin n1) ℝ :=
  fun i j => if i.val = j.val then s j else 0

def IsSingularValues (n3 n1 : ℕ) (s : Fin n1 → ℝ) : Prop :=
  (∀ i : Fin n1, 0 ≤ s i) ∧
  (∀ i : Fin n1, n3 ≤ i.val → s i = 0) ∧
  (∀ i j : Fin n1, i.val < j.val → s j ≤ s i)

def HasAlignedSVD (n1 n3 : ℕ)
    (S11 : Matrix (Fin n1) (Fin n1) ℝ)
    (S31 : Matrix (Fin n3) (Fin n1) ℝ) : Prop :=
  ∃ (U : Matrix (Fin n3) (Fin n3) ℝ)
    (V : Matrix (Fin n1) (Fin n1) ℝ)
    (D : Matrix (Fin n1) (Fin n1) ℝ)
    (sv : Fin n1 → ℝ),
    IsOrth U ∧ IsOrth V ∧ IsDiag D ∧
    (∀ i : Fin n1, 0 < D i i) ∧
    IsSingularValues n3 n1 sv ∧
    S11 = V * D * Matrix.transpose V ∧
    S31 = U * diagRect n3 n1 sv * Matrix.transpose V

def IsFinalFixedPoint (n1 n2 n3 p : ℕ)
    (x : Fin p → Fin n1 → ℝ) (y : Fin p → Fin n3 → ℝ)
    (A : Matrix (Fin n2) (Fin n1) ℝ) (B : Matrix (Fin n3) (Fin n2) ℝ) : Prop :=
  (Matrix.transpose B * (sigma31 n3 n1 p x y -
      B * A * sigma11 n1 p x) = (0 : Matrix (Fin n2) (Fin n1) ℝ) ∧
    (sigma31 n3 n1 p x y -
      B * A * sigma11 n1 p x) * Matrix.transpose A =
        (0 : Matrix (Fin n3) (Fin n2) ℝ)) ∧
  ∀ (A' : Matrix (Fin n2) (Fin n1) ℝ)
    (B' : Matrix (Fin n3) (Fin n2) ℝ),
    trainingError n1 n2 n3 p x y A B ≤
      trainingError n1 n2 n3 p x y A' B'

def claim_1 : Prop :=
  ∀ (n1 n2 n3 p : ℕ),
    0 < p → 0 < n1 → 0 < n2 → 0 < n3 →
    n2 < n1 → n2 < n3 →
    ∀ (x : Fin p → Fin n1 → ℝ) (y : Fin p → Fin n3 → ℝ),
      HasAlignedSVD n1 n3 (sigma11 n1 p x) (sigma31 n3 n1 p x y) →
      ∀ (A : Matrix (Fin n2) (Fin n1) ℝ)
        (B : Matrix (Fin n3) (Fin n2) ℝ),
        IsFinalFixedPoint n1 n2 n3 p x y A B →
        IsBestRankApprox n2 n3 n1
          (sigma31 n3 n1 p x y * (sigma11 n1 p x)⁻¹)
          (B * A)

end Audit.A10265s68
