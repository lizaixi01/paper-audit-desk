import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3672s14

def NonnegativeMatrix {m n : ℕ} (A : Fin m → Fin n → ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

def MatrixNormOne {m n : ℕ} (A : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

def TraceAAStar {m n : ℕ} (A : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

def MatrixEnergy {m : ℕ} (σ : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, σ i

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (α : ℝ) (σ : Fin m → ℝ),
    2 ≤ m →
    m ≤ n →
    NonnegativeMatrix A →
    (∀ i : Fin m, ∀ j : Fin n, A i j ≤ α) →
    (∃ i : Fin m, ∃ j : Fin n, A i j = α) →
    MatrixNormOne A ≥ (n : ℝ) * α →
    (∀ i : Fin m, 0 ≤ σ i) →
    (∀ i j : Fin m, i.val ≤ j.val → σ j ≤ σ i) →
    (∑ i : Fin m, (σ i) ^ 2 = TraceAAStar A) →
    MatrixEnergy σ ≤
      MatrixNormOne A / Real.sqrt ((m : ℝ) * (n : ℝ)) +
        Real.sqrt (((m : ℝ) - 1) *
          (TraceAAStar A - (MatrixNormOne A) ^ 2 / ((m : ℝ) * (n : ℝ)))) ∧
    MatrixNormOne A / Real.sqrt ((m : ℝ) * (n : ℝ)) +
        Real.sqrt (((m : ℝ) - 1) *
          (TraceAAStar A - (MatrixNormOne A) ^ 2 / ((m : ℝ) * (n : ℝ)))) ≤
      α * (Real.sqrt (n : ℝ) * ((m : ℝ) + Real.sqrt (m : ℝ)) / 2)

end Audit.A3672s14
