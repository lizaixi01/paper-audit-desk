import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s48

def paperSymmetric {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  ∀ (i j : ι), A i j = A j i

def paperQuadForm {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, (v i) * (A i j) * (v j)

def paperIsPSD {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) : Prop :=
  paperSymmetric A ∧ ∀ v : ι → ℝ, 0 ≤ paperQuadForm A v

def paperBlockMatrix {n1 n2 : ℕ}
    (W1 : Matrix (Fin n1) (Fin n1) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ)
    (W2 : Matrix (Fin n2) (Fin n2) ℝ) :
    Matrix (Fin n1 ⊕ Fin n2) (Fin n1 ⊕ Fin n2) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl a, Sum.inl b => W1 a b
    | Sum.inl a, Sum.inr b => X a b
    | Sum.inr a, Sum.inl b => X b a
    | Sum.inr a, Sum.inr b => W2 a b

def paperTrace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, A i i

def paperIsContraction {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ,
    (∑ i : Fin m, (∑ j : Fin n, (Y i j) * (v j)) ^ 2)
      ≤ ∑ j : Fin n, (v j) ^ 2

noncomputable def paperNuclearNorm {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ |
    ∃ Y : Matrix (Fin m) (Fin n) ℝ,
      paperIsContraction Y ∧
      t = ∑ i : Fin m, ∑ j : Fin n, (Y i j) * (X i j) }

def paperFeasible {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  ∀ (i : Fin n1) (j : Fin n2), (i, j) ∈ Ω → X i j = M i j

def paperNuclearMinimizer {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  paperFeasible M Ω X ∧
    ∀ Z : Matrix (Fin n1) (Fin n2) ℝ,
      paperFeasible M Ω Z →
        paperNuclearNorm X ≤ paperNuclearNorm Z

def paperBlockFeasible {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ)
    (W1 : Matrix (Fin n1) (Fin n1) ℝ)
    (W2 : Matrix (Fin n2) (Fin n2) ℝ) : Prop :=
  paperFeasible M Ω X ∧
    paperIsPSD (paperBlockMatrix W1 X W2)

def paperBlockMinimizer {n1 n2 : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (Ω : Finset (Fin n1 × Fin n2))
    (X : Matrix (Fin n1) (Fin n2) ℝ)
    (W1 : Matrix (Fin n1) (Fin n1) ℝ)
    (W2 : Matrix (Fin n2) (Fin n2) ℝ) : Prop :=
  paperBlockFeasible M Ω X W1 W2 ∧
    ∀ (X' : Matrix (Fin n1) (Fin n2) ℝ)
      (W1' : Matrix (Fin n1) (Fin n1) ℝ)
      (W2' : Matrix (Fin n2) (Fin n2) ℝ),
      paperBlockFeasible M Ω X' W1' W2' →
        paperTrace W1 + paperTrace W2 ≤ paperTrace W1' + paperTrace W2'

def claim_1 : Prop :=
  ∀ (n1 n2 : ℕ), 0 < n1 → 0 < n2 →
    ∀ (M : Matrix (Fin n1) (Fin n2) ℝ)
      (Ω : Finset (Fin n1 × Fin n2))
      (X : Matrix (Fin n1) (Fin n2) ℝ),
      paperNuclearMinimizer M Ω X ↔
        ∃ (W1 : Matrix (Fin n1) (Fin n1) ℝ)
          (W2 : Matrix (Fin n2) (Fin n2) ℝ),
          paperBlockMinimizer M Ω X W1 W2

end Audit.A10219s48
