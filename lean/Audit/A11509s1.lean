import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11509s1

open Matrix BigOperators

/-- Standard Euclidean dot product on Fin m -> R. -/
def dot {m : ℕ} (u v : Fin m → ℝ) : ℝ := ∑ j : Fin m, u j * v j

/-- Squared Euclidean norm on Fin n -> R. -/
def sqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i : Fin n, (v i) ^ 2

/-- The four Moore-Penrose pseudoinverse equations for a real matrix M. -/
def IsMoorePenrose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (P : Matrix (Fin b) (Fin a) ℝ) : Prop :=
  M * P * M = M ∧ P * M * P = P ∧ (M * P)ᵀ = M * P ∧ (P * M)ᵀ = P * M

/-- Orthogonal projection matrix onto a linear subspace K of Fin m -> R. -/
def IsOrthProj {m : ℕ} (K : Submodule ℝ (Fin m → ℝ)) (P : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ (∀ v, P.mulVec v ∈ K) ∧ (∀ v ∈ K, P.mulVec v = v)

/-- Subspace of vectors killed by rows of D outside the active set A (D_{-A}). -/
def inactiveNull {r m : ℕ} (D : Matrix (Fin r) (Fin m) ℝ) (A : Set (Fin r)) :
    Submodule ℝ (Fin m → ℝ) where
  carrier := {v | ∀ i, i ∉ A → D.mulVec v i = 0}
  add_mem' {u v} hu hv i hi := by
    simp [Matrix.mulVec_add, hu i hi, hv i hi]
  zero_mem' i _ := by simp
  smul_mem' c {v} hv i hi := by
    simp [Matrix.mulVec_smul, hv i hi]

/-- Nullspace of a matrix M. -/
def matNull {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : Submodule ℝ (Fin b → ℝ) where
  carrier := {v | M.mulVec v = 0}
  add_mem' {u v} hu hv := by
    change M.mulVec (u + v) = 0
    rw [Matrix.mulVec_add, hu, hv, add_zero]
  zero_mem' := by change M.mulVec 0 = 0; simp
  smul_mem' c {v} hv := by
    change M.mulVec (c • v) = 0
    rw [Matrix.mulVec_smul, hv, smul_zero]

/-- Feasibility for the linear-constrained quadratic program (13): D phi >= 0 and L phi = 0. -/
def IsFeasible {r s m : ℕ} (D : Matrix (Fin r) (Fin m) ℝ) (L : Matrix (Fin s) (Fin m) ℝ)
    (φ : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ D.mulVec φ i) ∧ L.mulVec φ = 0

/-- Objective (1/2) ||y - Xtilde phi||_2^2 + w^T phi of problem (13) (strong hierarchical lasso with quadratic loss). -/
noncomputable def qpObj {n m : ℕ} (Xtilde : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (w : Fin m → ℝ)
    (φ : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * sqNorm (y - Xtilde.mulVec φ) + dot w φ

/-- Optimal solution predicate for the quadratic-loss strong hierarchical lasso problem (13). -/
def IsQPSolution {n m r s : ℕ} (Xtilde : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ)
    (w : Fin m → ℝ) (D : Matrix (Fin r) (Fin m) ℝ) (L : Matrix (Fin s) (Fin m) ℝ)
    (φhat : Fin m → ℝ) : Prop :=
  IsFeasible D L φhat ∧ ∀ φ, IsFeasible D L φ → qpObj Xtilde y w φhat ≤ qpObj Xtilde y w φ

/-- Active set A(phihat) = {i : [D phihat]_i > 0} from Section 9.1 / Lemma 1. -/
def activeSet {r m : ℕ} (D : Matrix (Fin r) (Fin m) ℝ) (φhat : Fin m → ℝ) : Set (Fin r) :=
  {i | 0 < D.mulVec φhat i}

/-- Lemma 1 (arXiv:1205.5050v3, lem:project, L1799-L1821):
Characterization of any solution phihat to the quadratic-loss strong hierarchical lasso problem
(formulated in Section 9.1 eq. (13) as min_phi (1/2)||y - Xtilde phi||^2 + w^T phi s.t. D phi >= 0, L phi = 0)
in terms of its active set A(phihat), orthogonal projection P onto null(L) cap null(D_{-A(phihat)}),
Moore-Penrose pseudoinverses (Xtilde P)^+ and (P Xtilde^T)^+, and a nullspace component
b in null(Xtilde) cap null(L) cap null(D_{-A(phihat)}). -/
def claim_1 : Prop :=
  ∀ (n m r s : ℕ)
    (Xtilde : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ) (w : Fin m → ℝ)
    (D : Matrix (Fin r) (Fin m) ℝ) (L : Matrix (Fin s) (Fin m) ℝ)
    (φhat : Fin m → ℝ),
    IsQPSolution Xtilde y w D L φhat →
    let A := activeSet D φhat
    let K : Submodule ℝ (Fin m → ℝ) := matNull L ⊓ inactiveNull D A
    ∀ (P : Matrix (Fin m) (Fin m) ℝ)
      (XP_pinv : Matrix (Fin m) (Fin n) ℝ)
      (PXt_pinv : Matrix (Fin n) (Fin m) ℝ),
      IsOrthProj K P →
      IsMoorePenrose (Xtilde * P) XP_pinv →
      IsMoorePenrose (P * Xtildeᵀ) PXt_pinv →
      ∃ b : Fin m → ℝ,
        b ∈ matNull Xtilde ⊓ K ∧
        φhat = XP_pinv.mulVec (y - PXt_pinv.mulVec w) + b ∧
        ∀ i ∈ A, 0 < D.mulVec (XP_pinv.mulVec (y - PXt_pinv.mulVec w) + b) i

end Audit.A11509s1
