import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s3

def AdjOf {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then ∑ k, M i k else -M i j

def LoopLessPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => M i j - if i = j then ∑ k, M i k else 0

def Irred {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => x ≠ y ∧ A x y ≠ 0) i j

def IsAdj {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Matrix.transpose A = A ∧ (∀ i j, 0 ≤ A i j) ∧ Irred A

def LoopyOf {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then ∑ k, A i k else -A i j

def IsLoopy {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ A, IsAdj A ∧ M = LoopyOf A

def IsStrictlyLoopy {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ A, IsAdj A ∧ M = LoopyOf A ∧ ∃ i, 0 < A i i

def IsLoopLess {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ A, IsAdj A ∧ M = LoopyOf A ∧ ∀ i, A i i = 0

def InteriorBlock {n a : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ha : a ≤ n) :
    Matrix (Fin (n - a)) (Fin (n - a)) ℝ :=
  fun p q => Q ⟨a + p.val, by have hp := p.isLt; omega⟩ ⟨a + q.val, by have hq := q.isLt; omega⟩

noncomputable def KronRed {n a : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (ha : a ≤ n) :
    Matrix (Fin a) (Fin a) ℝ :=
  fun i j => Q (Fin.castLE ha i) (Fin.castLE ha j)
    - ∑ p : Fin (n - a), ∑ q : Fin (n - a),
        Q (Fin.castLE ha i) ⟨a + p.val, by have hp := p.isLt; omega⟩
          * ((InteriorBlock Q ha)⁻¹ p q)
          * Q ⟨a + q.val, by have hq := q.isLt; omega⟩ (Fin.castLE ha j)

def IsIterSeq {n a : ℕ} (ha : a ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (Qseq : ∀ ℓ : ℕ, ℓ ≤ n - a → Matrix (Fin (n - ℓ)) (Fin (n - ℓ)) ℝ) : Prop :=
  Qseq 0 (Nat.zero_le _) = Q ∧
  ∀ ℓ : ℕ, ∀ hℓ1 : 1 ≤ ℓ, ∀ hℓ : ℓ ≤ n - a, ∀ i j : Fin (n - ℓ),
    Qseq ℓ hℓ i j =
      Qseq (ℓ - 1) (by omega) ⟨i.val, by have hi := i.isLt; omega⟩ ⟨j.val, by have hj := j.isLt; omega⟩
      - Qseq (ℓ - 1) (by omega) ⟨i.val, by have hi := i.isLt; omega⟩ ⟨n - ℓ, by omega⟩
        * Qseq (ℓ - 1) (by omega) ⟨j.val, by have hj := j.isLt; omega⟩ ⟨n - ℓ, by omega⟩
        / Qseq (ℓ - 1) (by omega) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩

def claim_1 : Prop :=
  ∀ (n a : ℕ) (ha2 : 2 ≤ a) (han : a < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (Aorig : Matrix (Fin n) (Fin n) ℝ),
    IsAdj Aorig → Q = LoopyOf Aorig →
    ∀ (Qseq : ∀ ℓ : ℕ, ℓ ≤ n - a → Matrix (Fin (n - ℓ)) (Fin (n - ℓ)) ℝ),
    IsIterSeq han.le Q Qseq →
    (∀ ℓ : ℕ, ∀ hℓ1 : 1 ≤ ℓ, ∀ hℓ : ℓ ≤ n - a,
      Qseq (ℓ - 1) (by omega) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩ ≠ 0 ∧
      (IsLoopy (Qseq (ℓ - 1) (by omega)) → IsLoopy (Qseq ℓ hℓ)) ∧
      (IsStrictlyLoopy (Qseq (ℓ - 1) (by omega)) → IsStrictlyLoopy (Qseq ℓ hℓ)) ∧
      (IsLoopLess (Qseq (ℓ - 1) (by omega)) → IsLoopLess (Qseq ℓ hℓ))) ∧
    (∀ i j : Fin (n - (n - a)),
      Qseq (n - a) (Nat.le_refl _) i j =
        KronRed Q han.le ⟨i.val, by have hi := i.isLt; omega⟩ ⟨j.val, by have hj := j.isLt; omega⟩) ∧
    (∀ ℓ : ℕ, ∀ hℓ1 : 1 ≤ ℓ, ∀ hℓ : ℓ ≤ n - a, ∀ i : Fin (n - ℓ),
      (∑ j, Qseq ℓ hℓ i j) = AdjOf (Qseq ℓ hℓ) i i ∧
      (AdjOf (Qseq (ℓ - 1) (by omega)) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩ = 0 →
        (∑ j, Qseq ℓ hℓ i j) =
          AdjOf (Qseq (ℓ - 1) (by omega)) ⟨i.val, by have hi := i.isLt; omega⟩ ⟨i.val, by have hi := i.isLt; omega⟩) ∧
      (0 < AdjOf (Qseq (ℓ - 1) (by omega)) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩ →
        (∑ j, Qseq ℓ hℓ i j) =
          AdjOf (Qseq (ℓ - 1) (by omega)) ⟨i.val, by have hi := i.isLt; omega⟩ ⟨i.val, by have hi := i.isLt; omega⟩
          + AdjOf (Qseq (ℓ - 1) (by omega)) ⟨i.val, by have hi := i.isLt; omega⟩ ⟨n - ℓ, by omega⟩
            * (1 - LoopLessPart (Qseq (ℓ - 1) (by omega)) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩
                / (LoopLessPart (Qseq (ℓ - 1) (by omega)) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩
                  + AdjOf (Qseq (ℓ - 1) (by omega)) ⟨n - ℓ, by omega⟩ ⟨n - ℓ, by omega⟩))))

end Audit.A3629s3
