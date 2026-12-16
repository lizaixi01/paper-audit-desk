import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s5

open Matrix Finset

noncomputable def lam {m : ℕ} (r : ℕ) (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (M.charpoly.roots.sort (· ≤ ·)).getD (r - 1) 0

def laplacianOf {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun i => ∑ j, A i j) - A

def loopyLaplacianOf {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  laplacianOf A + diagonal (fun i => A i i)

def adjacencyOfLoopy {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  of (fun i j => if i = j then ∑ t, Q i t else - Q i j)

def embTop {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

def embBot {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) : Fin n :=
  ⟨k + i.val, by have h := i.isLt; omega⟩

def subTopTop {n k : ℕ} (hk : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  of (fun i j => Q (embTop hk i) (embTop hk j))

def subTopBot {n k : ℕ} (hk : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n - k)) ℝ :=
  of (fun i j => Q (embTop hk i) (embBot hk j))

def subBotTop {n k : ℕ} (hk : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - k)) (Fin k) ℝ :=
  of (fun i j => Q (embBot hk i) (embTop hk j))

def subBotBot {n k : ℕ} (hk : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  of (fun i j => Q (embBot hk i) (embBot hk j))

noncomputable def kronReduced {n k : ℕ} (hk : k ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  subTopTop hk Q - subTopBot hk Q * (subBotBot hk Q)⁻¹ * subBotTop hk Q

noncomputable def mxOver {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  (Finset.univ.image f).max.getD 0

noncomputable def mnOver {m : ℕ} (f : Fin m → ℝ) : ℝ :=
  (Finset.univ.image f).min.getD 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, A i j = A j i) →
    (∀ i j, 0 ≤ A i j) →
    (∀ i j, Relation.ReflTransGen (fun a b : Fin n => a ≠ b ∧ A a b ≠ 0) i j) →
    2 ≤ k →
    (hk : k < n) →
    let Q := loopyLaplacianOf A
    let L := laplacianOf A
    let Qred := kronReduced (Nat.le_of_lt hk) Q
    let Qaa := subTopTop (Nat.le_of_lt hk) Q
    let Ared := adjacencyOfLoopy Qred
    let Lred := laplacianOf Ared
    (∀ r : ℕ, 1 ≤ r → r ≤ k →
      lam r Q ≤ lam r Qred ∧ lam r Qred ≤ lam r Qaa ∧ lam r Qaa ≤ lam (r + n - k) Q) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ k →
      (lam r Lred + mxOver (fun i : Fin k => Ared i i) ≥ lam r L + mnOver (fun i : Fin n => A i i)) ∧
      (lam r Lred + mnOver (fun i : Fin k => Ared i i) ≤ lam (r + n - k) L + mxOver (fun i : Fin n => A i i)))

end Audit.A3629s5
