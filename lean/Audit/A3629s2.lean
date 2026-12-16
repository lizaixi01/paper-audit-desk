import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s2

noncomputable def AdjOf {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then ∑ k : Fin n, Q i k else - Q i j

def IsLoopyLaplacianP {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i j : Fin n, i ≠ j → Q i j ≤ 0) ∧ ∀ i : Fin n, 0 ≤ ∑ k : Fin n, Q i k

def IsLooplessLaplacianP {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLoopyLaplacianP Q ∧ ∀ i : Fin n, ∑ k : Fin n, Q i k = 0

def IsStrictlyLoopyLaplacianP {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLoopyLaplacianP Q ∧ ∃ i : Fin n, 0 < ∑ k : Fin n, Q i k

def GraphIrredP {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ Q a b < 0) i j

noncomputable def augMat {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < p then
      if hj : j.val < p then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else - ∑ k : Fin p, M ⟨i.val, hi⟩ k
    else if hj : j.val < p then - ∑ k : Fin p, M ⟨j.val, hj⟩ k
    else s

noncomputable def schurMat {N a b : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin a → Fin N) (t : Fin b → Fin N) : Matrix (Fin a) (Fin a) ℝ :=
  M.submatrix r r - M.submatrix r t * (M.submatrix t t)⁻¹ * M.submatrix t r

def intEmb {n m : ℕ} (hm : m ≤ n) : Fin (n - m) → Fin n :=
  fun k => ⟨m + k.val, by have hk := k.isLt; omega⟩

def intEmbHat {n m : ℕ} (hm : m ≤ n) : Fin (n - m) → Fin (n + 1) :=
  fun k => ⟨m + k.val, by have hk := k.isLt; omega⟩

def remEmbHat {n m : ℕ} (hm : m ≤ n) : Fin (m + 1) → Fin (n + 1) :=
  fun i => if h : i.val < m then ⟨i.val, by omega⟩ else ⟨n, by omega⟩

noncomputable def lamAsc {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) : ℝ :=
  if h : A.IsHermitian then
    match ((Finset.univ.val.map h.eigenvalues).sort (· ≤ ·))[k.val]? with
    | some x => x
    | none => 0
  else 0

def claim_1 : Prop :=
  ∀ (n m : ℕ) (hm : m ≤ n) (hmn : m < n) (hm2 : 2 ≤ m)
    (Q : Matrix (Fin n) (Fin n) ℝ),
    IsStrictlyLoopyLaplacianP Q → GraphIrredP Q →
    let A : Matrix (Fin n) (Fin n) ℝ := AdjOf Q
    let Qhat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := augMat Q (∑ i : Fin n, A i i)
    let Qred : Matrix (Fin m) (Fin m) ℝ :=
      schurMat Q (Fin.castLE hm) (intEmb hm)
    let Qhatred : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      schurMat Qhat (remEmbHat hm) (intEmbHat hm)
    let Ared : Matrix (Fin m) (Fin m) ℝ := AdjOf Qred
    let sRed : ℝ :=
      ∑ i : Fin n, if h : i.val < m then Ared ⟨i.val, h⟩ ⟨i.val, h⟩ else 0
    (IsLooplessLaplacianP Qhat ∧ GraphIrredP Qhat) ∧
    (lamAsc Qhat ⟨0, Nat.zero_lt_succ n⟩ = 0 ∧
      lamAsc Qhat ⟨0, Nat.zero_lt_succ n⟩ < lamAsc Q ⟨0, by omega⟩ ∧
      ∀ r : Fin n,
        lamAsc Qhat r.castSucc ≤ lamAsc Q r ∧
        lamAsc Q r ≤ lamAsc Qhat ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) ∧
    Qhatred = augMat Qred sRed

end Audit.A3629s2
