import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3688s1

noncomputable def gramIsHermitian (n1 n2 : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ) :
    (M * M.conjTranspose).IsHermitian := by
  show (M * M.conjTranspose).conjTranspose = M * M.conjTranspose
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

noncomputable def singularValue (n1 n2 : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ)
    (i : Fin n1) : ℝ :=
  Real.sqrt ((gramIsHermitian n1 n2 M).eigenvalues i)

noncomputable def nuclearNorm (n1 n2 : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ i, singularValue n1 n2 M i

noncomputable def ellOneNorm (n1 n2 : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j|

noncomputable def pcpObjective (n1 n2 : ℕ) (lam : ℝ)
    (L S : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  nuclearNorm n1 n2 L + lam * ellOneNorm n1 n2 S

def matrixSupport (n1 n2 : ℕ) (S : Matrix (Fin n1) (Fin n2) ℝ) :
    Set (Fin n1 × Fin n2) :=
  {p | S p.1 p.2 ≠ 0}

def IsTrimmedVersion (n1 n2 : ℕ) (S' S : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  matrixSupport n1 n2 S' ⊆ matrixSupport n1 n2 S ∧
    ∀ i j, S' i j ≠ 0 → S' i j = S i j

def IsUniqueExactSolution (n1 n2 : ℕ) (lam : ℝ)
    (M L0 S0 : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  L0 + S0 = M ∧
    ∀ L S : Matrix (Fin n1) (Fin n2) ℝ, L + S = M →
      pcpObjective n1 n2 lam L S ≤ pcpObjective n1 n2 lam L0 S0 →
        L = L0 ∧ S = S0

def IsExactSolution (n1 n2 : ℕ) (lam : ℝ)
    (M L0 S0 : Matrix (Fin n1) (Fin n2) ℝ) : Prop :=
  L0 + S0 = M ∧
    ∀ L S : Matrix (Fin n1) (Fin n2) ℝ, L + S = M →
      pcpObjective n1 n2 lam L0 S0 ≤ pcpObjective n1 n2 lam L S

def claim_1 : Prop :=
  ∀ (n1 n2 : ℕ) (lam : ℝ) (L0 S0 S0' : Matrix (Fin n1) (Fin n2) ℝ),
    IsUniqueExactSolution n1 n2 lam (L0 + S0) L0 S0 →
    IsTrimmedVersion n1 n2 S0' S0 →
    IsExactSolution n1 n2 lam (L0 + S0') L0 S0'

end Audit.A3688s1
