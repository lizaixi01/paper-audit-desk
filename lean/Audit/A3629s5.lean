import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s5

noncomputable def sortedEigenvalue {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (r : Fin m) : ℝ :=
  if h : M.IsHermitian then h.eigenvalues r else 0

def loopyLaplacian {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  M.IsSymm ∧ (∀ i j : Fin m, i ≠ j → M i j ≤ 0) ∧ (∀ i : Fin m, 0 ≤ ∑ j : Fin m, M i j)

def lapIrreducible {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ s : Finset (Fin m), s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j : Fin m, j ∉ s ∧ M i j ≠ 0

def adjOf {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then ∑ k : Fin m, Q i k else - Q i j

def looplessOf {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then ∑ k : Fin m, (if i = k then 0 else - Q i k) else - Q i j

def interiorIdx {n k : ℕ} (h : k ≤ n) (i : Fin (n - k)) : Fin n :=
  ⟨k + i.val, by have := i.isLt; omega⟩

noncomputable def schurComplement {n k : ℕ} (h : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Q.submatrix (Fin.castLE h) (Fin.castLE h)
    - Q.submatrix (Fin.castLE h) (interiorIdx h)
      * (Q.submatrix (interiorIdx h) (interiorIdx h))⁻¹
      * Q.submatrix (interiorIdx h) (Fin.castLE h)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (_h2 : 2 ≤ k) (hk : k < n),
    loopyLaplacian Q → lapIrreducible Q →
    let Qred := schurComplement (Nat.le_of_lt hk) Q
    let Ared := adjOf Qred
    let Lred := looplessOf Qred
    let L := looplessOf Q
    let A := adjOf Q
    let Qaa := Q.submatrix (Fin.castLE (Nat.le_of_lt hk)) (Fin.castLE (Nat.le_of_lt hk))
    (∀ r : Fin k,
      sortedEigenvalue Q ⟨r.val, by have := r.isLt; omega⟩ ≤ sortedEigenvalue Qred r ∧
      sortedEigenvalue Qred r ≤ sortedEigenvalue Qaa r ∧
      sortedEigenvalue Qaa r ≤ sortedEigenvalue Q ⟨r.val + n - k, by have := r.isLt; omega⟩)
    ∧ (∀ r : Fin k,
      sortedEigenvalue L ⟨r.val, by have := r.isLt; omega⟩ + ⨅ i : Fin n, A i i
        ≤ sortedEigenvalue Lred r + ⨆ i : Fin k, Ared i i
      ∧ sortedEigenvalue Lred r + ⨅ i : Fin k, Ared i i
        ≤ sortedEigenvalue L ⟨r.val + n - k, by have := r.isLt; omega⟩ + ⨆ i : Fin n, A i i)

end Audit.A3629s5
