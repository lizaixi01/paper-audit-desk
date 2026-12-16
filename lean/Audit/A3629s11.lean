import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s11

def IsMP {k : Nat} (M P : Matrix (Fin k) (Fin k) Real) : Prop :=
  M * P * M = M ∧ P * M * P = P ∧ (M * P).transpose = M * P ∧ (P * M).transpose = P * M

noncomputable def pinvM {k : Nat} (M : Matrix (Fin k) (Fin k) Real) : Matrix (Fin k) (Fin k) Real := by
  classical
  exact if h : Exists fun P => IsMP M P then Classical.choose h else 0

def IrredMat {k : Nat} (M : Matrix (Fin k) (Fin k) Real) : Prop :=
  ∀ i j, ∃ t : Nat, (M ^ t) i j ≠ 0

def lapMat {k : Nat} (A : Matrix (Fin k) (Fin k) Real) : Matrix (Fin k) (Fin k) Real :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A

def loopyMat {k : Nat} (A : Matrix (Fin k) (Fin k) Real) : Matrix (Fin k) (Fin k) Real :=
  lapMat A + Matrix.diagonal (fun i => A i i)

def augMat {k : Nat} (A Q : Matrix (Fin k) (Fin k) Real) : Matrix (Fin (k + 1)) (Fin (k + 1)) Real :=
  Matrix.of fun i j =>
    if hi : i.val < k then
      if hj : j.val < k then Q ⟨i.val, hi⟩ ⟨j.val, hj⟩ else - A ⟨i.val, hi⟩ ⟨i.val, hi⟩
    else if hj : j.val < k then - A ⟨j.val, hj⟩ ⟨j.val, hj⟩ else ∑ t, A t t

def effEl {k : Nat} (P : Matrix (Fin k) (Fin k) Real) (i j : Fin k) : Real :=
  ∑ a, ∑ b, (((if a = i then (1 : Real) else 0) - (if a = j then (1 : Real) else 0)) * P a b * ((if b = i then (1 : Real) else 0) - (if b = j then (1 : Real) else 0)))

noncomputable def effMat {k : Nat} (Q : Matrix (Fin k) (Fin k) Real) : Matrix (Fin k) (Fin k) Real :=
  Matrix.of fun i j => effEl (pinvM Q) i j

def embB {n m : Nat} (h : m ≤ n) : Fin m → Fin n :=
  fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩

def embI {n m : Nat} : Fin (n - m) → Fin n :=
  fun j => ⟨m + j.val, by have hj := j.isLt; omega⟩

noncomputable def kronRed {n m : Nat} (h : m ≤ n) (Q : Matrix (Fin n) (Fin n) Real) : Matrix (Fin m) (Fin m) Real :=
  Matrix.of fun i j =>
    Q (embB h i) (embB h j) - ∑ a : Fin (n - m), ∑ b : Fin (n - m),
      Q (embB h i) (embI b) * ((Q.submatrix embI embI)⁻¹ b a) * Q (embI a) (embB h j)

def adjOfLoopy {k : Nat} (Q : Matrix (Fin k) (Fin k) Real) : Matrix (Fin k) (Fin k) Real :=
  Matrix.of fun i j => if i = j then - Q i j + ∑ t, (if t = i then (0 : Real) else Q i t) else - Q i j

def claim_1 : Prop :=
  ∀ (n : Nat) (A : Matrix (Fin n) (Fin n) Real),
    A.transpose = A →
    (∀ i j, 0 ≤ A i j) →
    IrredMat A →
    let Q : Matrix (Fin n) (Fin n) Real := loopyMat A
    let L : Matrix (Fin n) (Fin n) Real := lapMat A
    let R : Matrix (Fin n) (Fin n) Real := effMat Q
    let Qhat : Matrix (Fin (n + 1)) (Fin (n + 1)) Real := augMat A Q
    let Rhat : Matrix (Fin (n + 1)) (Fin (n + 1)) Real := effMat Qhat
    ((∀ i, A i i = 0) →
      ∀ i j : Fin n,
        pinvM Q i j = -1 / 2 * (R i j - (1 / (n : Real)) * ∑ k, (R i k + R j k) + (1 / ((n : Real) ^ 2)) * ∑ k, ∑ l, R k l) ∧
        pinvM L i j = -1 / 2 * (R i j - (1 / (n : Real)) * ∑ k, (R i k + R j k) + (1 / ((n : Real) ^ 2)) * ∑ k, ∑ l, R k l)) ∧
    ((∃ i, 0 < A i i) →
      (∀ i j : Fin (n + 1),
        pinvM Qhat i j = -1 / 2 * (Rhat i j - (1 / ((n : Real) + 1)) * ∑ k, (Rhat i k + Rhat j k) + (1 / (((n : Real) + 1) ^ 2)) * ∑ k, ∑ l, Rhat k l)) ∧
       (∀ i j : Fin n,
        (Q⁻¹) i j = 1 / 2 * (Rhat (Fin.castSucc i) (Fin.last n) + Rhat (Fin.castSucc j) (Fin.last n) - Rhat (Fin.castSucc i) (Fin.castSucc j)))) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (hmn : m < n),
      let Qred : Matrix (Fin m) (Fin m) Real := kronRed (le_of_lt hmn) Q
      let Ared : Matrix (Fin m) (Fin m) Real := adjOfLoopy Qred
      let Qhatred : Matrix (Fin (m + 1)) (Fin (m + 1)) Real := augMat Ared Qred
      let Rred : Matrix (Fin m) (Fin m) Real := effMat Qred
      let Rhatred : Matrix (Fin (m + 1)) (Fin (m + 1)) Real := effMat Qhatred
      (((∀ i, A i i = 0) →
        ∀ i j : Fin m,
          pinvM Qred i j = -1 / 2 * (Rred i j - (1 / (m : Real)) * ∑ k, (Rred i k + Rred j k) + (1 / ((m : Real) ^ 2)) * ∑ k, ∑ l, Rred k l)) ∧
       ((∃ i, 0 < A i i) →
        (∀ i j : Fin (m + 1),
          pinvM Qhatred i j = -1 / 2 * (Rhatred i j - (1 / ((m : Real) + 1)) * ∑ k, (Rhatred i k + Rhatred j k) + (1 / (((m : Real) + 1) ^ 2)) * ∑ k, ∑ l, Rhatred k l)) ∧
         (∀ i j : Fin m,
          (Qred⁻¹) i j = 1 / 2 * (Rhatred (Fin.castSucc i) (Fin.last m) + Rhatred (Fin.castSucc j) (Fin.last m) - Rhatred (Fin.castSucc i) (Fin.castSucc j))))))

end Audit.A3629s11
