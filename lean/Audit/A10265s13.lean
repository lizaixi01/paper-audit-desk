import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s13

open scoped BigOperators

def vecOuter {m n : Nat} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => a i * b j

def inputCorr {N1 P : Nat} (x : Fin P → Fin N1 → ℝ) :
    Matrix (Fin N1) (Fin N1) ℝ :=
  ∑ μ : Fin P, vecOuter (x μ) (x μ)

def inputOutputCorr {N3 N1 P : Nat}
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  ∑ μ : Fin P, vecOuter (y μ) (x μ)

def frobeniusSq {m n : Nat} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2

def RankLE (r : Nat) {m n : Nat} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ A : Matrix (Fin m) (Fin r) ℝ,
  ∃ B : Matrix (Fin r) (Fin n) ℝ, M = A * B

def IsOrthogonal {n : Nat} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose Q * Q = 1

def IsSingularMatrix {N3 N1 : Nat}
    (S : Matrix (Fin N3) (Fin N1) ℝ) : Prop :=
  (∀ (i : Fin N3) (j : Fin N1), i.val ≠ j.val → S i j = 0) ∧
  (∀ k : Fin (Nat.min N3 N1),
    0 ≤ S
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left N3 N1)⟩
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_right N3 N1)⟩) ∧
  (∀ k l : Fin (Nat.min N3 N1), k.val ≤ l.val →
    S
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left N3 N1)⟩
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_right N3 N1)⟩
    ≥
    S
      ⟨l.val, lt_of_lt_of_le l.isLt (Nat.min_le_left N3 N1)⟩
      ⟨l.val, lt_of_lt_of_le l.isLt (Nat.min_le_right N3 N1)⟩)

def truncatedSVD {N3 N1 N2 : Nat}
    (h32 : N2 < N3) (h21 : N2 < N1)
    (U : Matrix (Fin N3) (Fin N3) ℝ)
    (S : Matrix (Fin N3) (Fin N1) ℝ)
    (V : Matrix (Fin N1) (Fin N1) ℝ) :
    Matrix (Fin N3) (Fin N1) ℝ :=
  fun i j =>
    ∑ α : Fin N2,
      U i ⟨α.val, lt_trans α.isLt h32⟩ *
      S ⟨α.val, lt_trans α.isLt h32⟩
        ⟨α.val, lt_trans α.isLt h21⟩ *
      V j ⟨α.val, lt_trans α.isLt h21⟩

def IsBestRankApprox (r : Nat) {N3 N1 : Nat}
    (Sigma31 T : Matrix (Fin N3) (Fin N1) ℝ) : Prop :=
  RankLE r T ∧
    ∀ M : Matrix (Fin N3) (Fin N1) ℝ,
      RankLE r M →
        frobeniusSq (Sigma31 - T) ≤ frobeniusSq (Sigma31 - M)

def IsGloballyStableFixedPoint {N1 N2 N3 : Nat}
    (Sigma31 : Matrix (Fin N3) (Fin N1) ℝ)
    (W21 : Matrix (Fin N2) (Fin N1) ℝ)
    (W32 : Matrix (Fin N3) (Fin N2) ℝ) : Prop :=
  Matrix.transpose W32 * (Sigma31 - W32 * W21) = 0 ∧
  (Sigma31 - W32 * W21) * Matrix.transpose W21 = 0 ∧
  ∀ (W21' : Matrix (Fin N2) (Fin N1) ℝ)
    (W32' : Matrix (Fin N3) (Fin N2) ℝ),
    frobeniusSq (Sigma31 - W32 * W21) ≤
      frobeniusSq (Sigma31 - W32' * W21')

def claim_1 : Prop :=
  ∀ (N1 N2 N3 P : Nat) (h21 : N2 < N1) (h32 : N2 < N3)
    (x : Fin P → Fin N1 → ℝ) (y : Fin P → Fin N3 → ℝ),
    inputCorr x = 1 →
    ∀ (U : Matrix (Fin N3) (Fin N3) ℝ)
      (S : Matrix (Fin N3) (Fin N1) ℝ)
      (V : Matrix (Fin N1) (Fin N1) ℝ),
      IsOrthogonal U →
      IsOrthogonal V →
      IsSingularMatrix S →
      inputOutputCorr x y = U * S * Matrix.transpose V →
      let T : Matrix (Fin N3) (Fin N1) ℝ :=
        truncatedSVD h32 h21 U S V
      IsBestRankApprox N2 (inputOutputCorr x y) T ∧
        ∀ (W21 : Matrix (Fin N2) (Fin N1) ℝ)
          (W32 : Matrix (Fin N3) (Fin N2) ℝ),
          IsGloballyStableFixedPoint (inputOutputCorr x y) W21 W32 →
            W32 * W21 = T

end Audit.A10265s13
