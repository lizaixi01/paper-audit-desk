import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s12

noncomputable def mpPinv {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := by
  classical
  exact if h : ∃ P : Matrix ι ι ℝ, Q * P * Q = Q ∧ P * Q * P = P ∧
      (Q * P).transpose = Q * P ∧ (P * Q).transpose = P * Q
    then Classical.choose h else 0

noncomputable def effRes {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  dotProduct (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    (Matrix.mulVec (mpPinv M) (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)))

def loopyOfAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A +
    Matrix.diagonal (fun i => A i i)

def isIrredAdj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < A x y) i j

noncomputable def kronRed {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (α : Finset (Fin n)) :
    Matrix {x // x ∈ α} {x // x ∈ α} ℝ :=
  Q.submatrix Subtype.val Subtype.val -
    (Q.submatrix Subtype.val (fun x : {x // x ∉ α} => x.val) *
      (Q.submatrix (fun x : {x // x ∉ α} => x.val)
        (fun x : {x // x ∉ α} => x.val))⁻¹ *
      Q.submatrix (fun x : {x // x ∉ α} => x.val) Subtype.val)

noncomputable def adjRedOf {m : ℕ} {α : Finset (Fin m)}
    (Qred : Matrix {x // x ∈ α} {x // x ∈ α} ℝ) [Fintype {x // x ∈ α}] :
    Matrix {x // x ∈ α} {x // x ∈ α} ℝ :=
  Matrix.of (fun i j => if i = j then ∑ k, Qred i k else -Qred i j)

def augMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then Q ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else -d ⟨i.val, hi⟩
    else if hj : j.val < n then -d ⟨j.val, hj⟩
    else ∑ k, d k)

noncomputable def QredMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Finset (Fin n)) :
    Matrix {x // x ∈ α} {x // x ∈ α} ℝ :=
  kronRed (loopyOfAdj A) α

noncomputable def AredMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Finset (Fin n)) :
    Matrix {x // x ∈ α} {x // x ∈ α} ℝ :=
  adjRedOf (QredMat A α)

def QhatMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  augMat (loopyOfAdj A) (fun i => A i i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)),
    (∀ i j, A i j = A j i) →
    (∀ i j, 0 ≤ A i j) →
    isIrredAdj A →
    α ⊂ Finset.univ →
    2 ≤ α.card →
    (((∀ i, A i i = 0) →
      (((∃ r : ℝ, 0 < r ∧ ∀ i j : {x // x ∈ α}, i ≠ j →
          effRes (loopyOfAdj A) i.val j.val = r) ↔
        (∃ a : ℝ, 0 < a ∧ ∀ i j : {x // x ∈ α}, i ≠ j →
          0 < AredMat A α i j ∧ AredMat A α i j = a)) ∧
      ∀ r a : ℝ, 0 < r → 0 < a →
        (∀ i j : {x // x ∈ α}, i ≠ j →
          effRes (loopyOfAdj A) i.val j.val = r) →
        (∀ i j : {x // x ∈ α}, i ≠ j →
          0 < AredMat A α i j ∧ AredMat A α i j = a) →
        r = 2 / ((α.card : ℝ) * a))) ∧
    ((∃ i, 0 < A i i) →
      (((∃ r : ℝ, 0 < r ∧
          (∀ i j : {x // x ∈ α}, i ≠ j →
            effRes (QhatMat A) (Fin.castSucc i.val) (Fin.castSucc j.val) = r) ∧
          (∃ g : ℝ, 0 < g ∧ ∀ i : {x // x ∈ α},
            effRes (QhatMat A) (Fin.castSucc i.val) (Fin.last n) = g)) ↔
        (∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 ≤ b ∧
          (∀ i j : {x // x ∈ α}, i ≠ j →
            0 < AredMat A α i j ∧ AredMat A α i j = a) ∧
          (∀ i : {x // x ∈ α},
            0 ≤ AredMat A α i i ∧ AredMat A α i i = b))) ∧
      ∀ r g a b : ℝ, 0 < r → 0 < g → 0 < a → 0 ≤ b →
        (∀ i j : {x // x ∈ α}, i ≠ j →
          effRes (QhatMat A) (Fin.castSucc i.val) (Fin.castSucc j.val) = r) →
        (∀ i : {x // x ∈ α},
          effRes (QhatMat A) (Fin.castSucc i.val) (Fin.last n) = g) →
        (∀ i j : {x // x ∈ α}, i ≠ j →
          0 < AredMat A α i j ∧ AredMat A α i j = a) →
        (∀ i : {x // x ∈ α},
          0 ≤ AredMat A α i i ∧ AredMat A α i i = b) →
        r = 2 / ((α.card : ℝ) * a + b) ∧
          g = (a + b) / (b * ((α.card : ℝ) * a + b)))))

end Audit.A3629s12
