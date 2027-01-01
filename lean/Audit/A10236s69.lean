import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s69

open scoped BigOperators

def rowGramQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j : κ, (∑ i : ι, A i j * x i) ^ 2

noncomputable def minGramQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : ι → ℝ, (∑ i : ι, x i ^ 2) = 1 ∧ r = rowGramQuadratic A x}

noncomputable def maxGramQuadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : ι → ℝ, (∑ i : ι, x i ^ 2) = 1 ∧ r = rowGramQuadratic A x}

noncomputable def minSingularValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (minGramQuadratic A)

noncomputable def maxSingularValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (maxGramQuadratic A)

def augmentedMatrix {n m p : ℕ}
    (Z : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin p) ℝ :=
  Sum.elim Z W

def claim_1 : Prop :=
  ∀ (n m p : ℕ), 0 < n → n < p →
    ∀ (Z : Matrix (Fin n) (Fin p) ℝ)
      (W : Matrix (Fin m) (Fin p) ℝ),
      minSingularValue (augmentedMatrix Z W) ≤ minSingularValue Z ∧
      maxSingularValue Z ≤ maxSingularValue (augmentedMatrix Z W)

end Audit.A10236s69
