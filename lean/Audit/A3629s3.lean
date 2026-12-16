import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s3

noncomputable def adjOfLoopy {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => if i = j then ∑ k : Fin d, Q i k else -Q i j

noncomputable def looplessLaplacian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => ∑ j : Fin d, A i j) - A

def IsLoopyLaplacian {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i j : Fin d, i ≠ j → Q i j ≤ 0) ∧ (∀ i : Fin d, 0 ≤ ∑ j : Fin d, Q i j)

def IsStrictlyLoopyLaplacian {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ ∃ i : Fin d, 0 < adjOfLoopy Q i i

def IsLooplessLaplacian {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ ∀ i : Fin d, adjOfLoopy Q i i = 0

def IsIrreducibleLoopyLaplacian {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsLoopyLaplacian Q ∧ Matrix.IsIrreducible (adjOfLoopy Q)

noncomputable def kronStep {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    M i.castSucc j.castSucc -
      M i.castSucc (Fin.last d) * M (Fin.last d) j.castSucc / M (Fin.last d) (Fin.last d)

noncomputable def kronIter {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    (l : ℕ) → Matrix (Fin (n - l)) (Fin (n - l)) ℝ
  | 0 => Q
  | l + 1 =>
    if h : l < n then
      kronStep (Matrix.of fun (i j : Fin ((n - (l + 1)) + 1)) =>
        kronIter Q l (Fin.cast (by omega) i) (Fin.cast (by omega) j))
    else 0

noncomputable def kronBlock22 {n m : ℕ} (hm : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - m)) (Fin (n - m)) ℝ :=
  Matrix.of fun i j =>
    Q ⟨m + i.val, by have := i.isLt; omega⟩ ⟨m + j.val, by have := j.isLt; omega⟩

noncomputable def kronRed {n m : ℕ} (hm : m ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  let Q11 : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => Q (Fin.castLE hm i) (Fin.castLE hm j)
  let Q12 : Matrix (Fin m) (Fin (n - m)) ℝ :=
    Matrix.of fun i j => Q (Fin.castLE hm i) ⟨m + j.val, by have := j.isLt; omega⟩
  let Q21 : Matrix (Fin (n - m)) (Fin m) ℝ :=
    Matrix.of fun i j => Q ⟨m + i.val, by have := i.isLt; omega⟩ (Fin.castLE hm j)
  let Q22 : Matrix (Fin (n - m)) (Fin (n - m)) ℝ := kronBlock22 hm Q
  Q11 - Q12 * Q22⁻¹ * Q21

def claim_1 : Prop :=
  ∀ (n m : ℕ), 2 ≤ m → ∀ (hmn : m < n) (Q : Matrix (Fin n) (Fin n) ℝ),
    IsIrreducibleLoopyLaplacian Q →
      ((∀ (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ n - m),
          let k_l : Fin (n - (l - 1)) := Fin.cast (by omega) (Fin.last (n - l))
          kronIter Q (l - 1) k_l k_l ≠ 0 ∧
          IsLoopyLaplacian (kronIter Q l) ∧
          (IsStrictlyLoopyLaplacian Q → IsStrictlyLoopyLaplacian (kronIter Q l)) ∧
          (IsLooplessLaplacian Q → IsLooplessLaplacian (kronIter Q l))) ∧
       ((kronBlock22 hmn.le Q).det ≠ 0 ∧
          ∀ i j : Fin m,
            kronRed hmn.le Q i j =
              kronIter Q (n - m) (Fin.cast (by omega) i) (Fin.cast (by omega) j)) ∧
       (∀ (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ n - m) (i : Fin (n - l)),
          let Ql := kronIter Q l
          let Qprev := kronIter Q (l - 1)
          let Al := adjOfLoopy Ql
          let Aprev := adjOfLoopy Qprev
          let Lprev := looplessLaplacian Aprev
          let i_prev : Fin (n - (l - 1)) := Fin.cast (by omega) i.castSucc
          let k_l : Fin (n - (l - 1)) := Fin.cast (by omega) (Fin.last (n - l))
          (∑ j : Fin (n - l), Ql i j = Al i i) ∧
          (Aprev k_l k_l = 0 → Al i i = Aprev i_prev i_prev) ∧
          (0 < Aprev k_l k_l →
            Al i i =
              Aprev i_prev i_prev +
                Aprev i_prev k_l *
                  (1 - Lprev k_l k_l / (Lprev k_l k_l + Aprev k_l k_l)))))

end Audit.A3629s3
