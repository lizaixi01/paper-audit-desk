import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s1

noncomputable def interiorNodes {ι : Type*} [Fintype ι] [DecidableEq ι] (α : Finset ι) : Finset ι :=
  Finset.univ \ α

def subM {ι : Type*} (M : Matrix ι ι ℝ) (s t : Finset ι) : Matrix ↥s ↥t ℝ :=
  M.submatrix Subtype.val Subtype.val

noncomputable def kronRed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (α : Finset ι) : Matrix ↥α ↥α ℝ :=
  subM Q α α -
    subM Q α (interiorNodes α) * (subM Q (interiorNodes α) (interiorNodes α))⁻¹ *
      subM Q (interiorNodes α) α

noncomputable def qac {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (α : Finset ι) : Matrix ↥α ↥(interiorNodes α) ℝ :=
  -(subM Q α (interiorNodes α) * (subM Q (interiorNodes α) (interiorNodes α))⁻¹)

noncomputable def adjOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then ∑ k, Q i k else -Q i j

noncomputable def lapOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Q - Matrix.diagonal (fun i => ∑ j, Q i j)

def IsSymmLoopyLap {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i j, i ≠ j → Q i j ≤ 0) ∧ (∀ i, 0 ≤ ∑ j, Q i j)

def IsIrredMat {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < adjOf Q a b) i j

def IsSymmStrictlyLoopyLap {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  IsSymmLoopyLap Q ∧ ∃ i, 0 < ∑ j, Q i j

def IsSymmLooplessLap {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  IsSymmLoopyLap Q ∧ ∀ i, ∑ j, Q i j = 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) (α : Finset (Fin n)),
    IsSymmLoopyLap Q →
    IsIrredMat Q →
    α ⊂ Finset.univ →
    2 ≤ α.card →
    IsUnit (subM Q (interiorNodes α) (interiorNodes α)) ∧
      (IsSymmLoopyLap Q → IsSymmLoopyLap (kronRed Q α)) ∧
      (IsSymmStrictlyLoopyLap Q → IsSymmStrictlyLoopyLap (kronRed Q α)) ∧
      (IsSymmLooplessLap Q → IsSymmLooplessLap (kronRed Q α)) ∧
      (∀ i j, 0 ≤ qac Q α i j) ∧
      ((IsIrredMat (subM Q (interiorNodes α) (interiorNodes α)) ∧
          ∀ i ∈ α, ∃ j ∈ interiorNodes α, Q i j < 0) →
        ∀ i j, 0 < qac Q α i j) ∧
      (IsSymmLooplessLap Q →
        qac Q α = qac (lapOf Q) α ∧ ∀ j, ∑ i, qac Q α i j = 1)

end Audit.A3629s1
