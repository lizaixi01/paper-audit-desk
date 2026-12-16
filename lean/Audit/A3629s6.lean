import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s6

noncomputable def lamNat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) : ℝ :=
  if hM : M.IsHermitian then
    if hk : 1 ≤ k ∧ k ≤ m then hM.eigenvalues ⟨m - k, by omega⟩ else 0
  else 0

def compEmb {n : ℕ} (β : Finset (Fin n)) : Fin (Finset.univ \ β).card → Fin n :=
  fun i => (Finset.univ \ β).orderEmbOfFin rfl i

def blockBB {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix {x // x ∈ β} {x // x ∈ β} ℝ :=
  A.submatrix Subtype.val Subtype.val

def blockCC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin (Finset.univ \ β).card) (Fin (Finset.univ \ β).card) ℝ :=
  A.submatrix (compEmb β) (compEmb β)

def blockCB {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin (Finset.univ \ β).card) {x // x ∈ β} ℝ :=
  A.submatrix (compEmb β) Subtype.val

def blockBC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix {x // x ∈ β} (Fin (Finset.univ \ β).card) ℝ :=
  A.submatrix Subtype.val (compEmb β)

noncomputable def schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin (Finset.univ \ β).card) (Fin (Finset.univ \ β).card) ℝ :=
  blockCC A β - blockCB A β * (blockBB A β)⁻¹ * blockBC A β

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)),
    A.IsHermitian → A.PosSemidef → β.Nonempty → β ≠ Finset.univ →
    (blockBB A β).det ≠ 0 →
    ∀ r : ℕ, r ∈ Finset.Icc 1 (n - β.card) →
      lamNat A r ≤ lamNat (schur A β) r ∧
      lamNat (schur A β) r ≤ lamNat (blockCC A β) r ∧
      lamNat (blockCC A β) r ≤ lamNat A (r + β.card)

end Audit.A3629s6
