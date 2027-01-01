import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s67

def IsOrthogonal (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.transpose * A = 1 ∧ A * A.transpose = 1

noncomputable def rectDiagSqrt (n p : ℕ) (h : n ≤ p) (μ : Fin n → ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun i j => if j = Fin.castLE h i then Real.sqrt (μ i) else 0

def diagExtend (n p : ℕ) (h : n ≤ p) (μ : Fin n → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j =>
    if i = j then
      if hi : i.val < n then μ ⟨i.val, hi⟩ else 0
    else 0

def diagFirstOnes (n p : ℕ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => if i = j then if i.val < n then 1 else 0 else 0

def rowOuter (p : ℕ) (U : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun a b => U i a * U i b

def IsMoorePenrose {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℝ)
    (B : Matrix (Fin c) (Fin r) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧
    (A * B).transpose = A * B ∧
    (B * A).transpose = B * A

noncomputable def mpInv {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) ℝ) :
    Matrix (Fin c) (Fin r) ℝ :=
  letI := Classical.propDecidable
  if h : ∃ B, IsMoorePenrose A B then Classical.choose h else 0

def claim_1 : Prop :=
  ∀ (n p : ℕ) (hnp : n < p) (Z : Matrix (Fin n) (Fin p) ℝ),
    LinearIndependent ℝ (fun i : Fin n => Z i) →
    ∃ (μ : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
      (U : Matrix (Fin p) (Fin p) ℝ),
      (∀ i : Fin n, 0 < μ i) ∧
      IsOrthogonal n V ∧
      IsOrthogonal p U ∧
      Z = V * rectDiagSqrt n p (Nat.le_of_lt hnp) μ * U ∧
      Z.transpose * Z =
        U.transpose * diagExtend n p (Nat.le_of_lt hnp) μ * U ∧
      mpInv (Z.transpose * Z) =
        (Finset.univ : Finset (Fin n)).sum
          (fun i : Fin n =>
            (μ i)⁻¹ • rowOuter p U (Fin.castLE (Nat.le_of_lt hnp) i)) ∧
      mpInv (Z.transpose * Z) * (Z.transpose * Z) =
        U.transpose * diagFirstOnes n p * U

end Audit.A10236s67
