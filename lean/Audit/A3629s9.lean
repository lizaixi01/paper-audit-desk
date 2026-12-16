import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s9

noncomputable def loopyLap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then A i i + ∑ k : Fin n, A i k else - A i j

noncomputable def looplessLap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then ∑ k : Fin n, A i k else - A i j

noncomputable def augLap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then loopyLap A ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
      else - A ⟨(i : ℕ), hi⟩ ⟨(i : ℕ), hi⟩
    else if hj : (j : ℕ) < n then - A ⟨(j : ℕ), hj⟩ ⟨(j : ℕ), hj⟩
    else ∑ k : Fin n, A k k

noncomputable def stdVec {m : ℕ} (i : Fin m) : Fin m → ℝ := fun k => if k = i then 1 else 0

noncomputable def quadForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * M i j * v j

noncomputable def pinv {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Classical.epsilon (fun P : Matrix (Fin m) (Fin m) ℝ =>
    M * P * M = M ∧ P * M * P = P ∧ (M * P).IsSymm ∧ (P * M).IsSymm)

noncomputable def effRes {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) : ℝ :=
  quadForm (pinv M) (stdVec i - stdVec j)

noncomputable def schurRed {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  let emb : Fin k → Fin n := Fin.castLE h
  let compl : Fin (n - k) → Fin n := fun j => ⟨k + (j : ℕ), by have := j.isLt; omega⟩
  Q.submatrix emb emb -
    Q.submatrix emb compl * (Q.submatrix compl compl)⁻¹ * Q.submatrix compl emb

def claim_1 : Prop :=
  ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (_h2 : 2 ≤ k) (hk : k < n),
    A.IsSymm →
    (∀ i j : Fin n, 0 ≤ A i j) →
    A.IsIrreducible →
    let Q := loopyLap A
    let L := looplessLap A
    let Qhat := augLap A
    let Qred := schurRed (Nat.le_of_lt hk) Q
    let R : Matrix (Fin n) (Fin n) ℝ := fun i j => effRes Q i j
    let Rbar : Matrix (Fin n) (Fin n) ℝ := fun i j => effRes L i j
    (∀ i j : Fin k,
      R (Fin.castLE (Nat.le_of_lt hk) i) (Fin.castLE (Nat.le_of_lt hk) j)
        = effRes Qred i j) ∧
    ((∃ i : Fin n, 0 < A i i) →
      (∀ i j : Fin n,
        R i j = quadForm Q⁻¹ (stdVec i - stdVec j) ∧
        R i j = effRes Qhat (Fin.castSucc i) (Fin.castSucc j)) ∧
      (∀ i j : Fin n, R i j ≤ Rbar i j))

end Audit.A3629s9
