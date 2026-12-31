import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s45

def screenedColumns {n p : ℕ} (M : Finset (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) M ℝ :=
  X.submatrix id (fun j : M => j.1)

def residual {n p : ℕ} (M : Finset (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (zeta : M → ℝ) : Fin n → ℝ :=
  y - (screenedColumns M X).mulVec zeta

def dantzigFeasible {n p : ℕ} (M : Finset (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam sigma : ℝ) (zeta : M → ℝ) : Prop :=
  ∀ j : M,
    |(screenedColumns M X).transpose.mulVec (residual M X y zeta) j|
      ≤ lam * sigma

def linearProgramFeasible {n p : ℕ} (M : Finset (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam sigma : ℝ) (u zeta : M → ℝ) : Prop :=
  (∀ j : M, -(u j) ≤ zeta j ∧ zeta j ≤ u j) ∧
  (∀ j : M,
    -(lam * sigma) ≤
      (screenedColumns M X).transpose.mulVec (residual M X y zeta) j ∧
    (screenedColumns M X).transpose.mulVec (residual M X y zeta) j
      ≤ lam * sigma)

def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (M : Finset (Fin p)) (lam sigma : ℝ),
    0 < lam →
    0 < sigma →
    (∀ zeta : M → ℝ,
      dantzigFeasible M X y lam sigma zeta →
      linearProgramFeasible M X y lam sigma (fun j => |zeta j|) zeta) ∧
    (∀ (u zeta : M → ℝ),
      linearProgramFeasible M X y lam sigma u zeta →
      dantzigFeasible M X y lam sigma zeta ∧
      (Finset.univ : Finset M).sum (fun j => |zeta j|) ≤
        (Finset.univ : Finset M).sum (fun j => u j))

end Audit.A10236s45
