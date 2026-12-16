import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3048s4

noncomputable def shiftM (n : ℕ) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℂ :=
  fun i j => if (i : ℕ) = ((j : ℕ) + 1) % (2 * n - 1) then 1 else 0

noncomputable def toepPlus (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℂ :=
  fun i j =>
    if h : (i : ℕ) < n ∧ (j : ℕ) < n then
      T ⟨(i : ℕ), h.1⟩ ⟨(j : ℕ), h.2⟩
    else 0

def IsToeplitz (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j k l : Fin n, (i : ℕ) + (l : ℕ) = (k : ℕ) + (j : ℕ) → T i j = T k l

def minTens (n : ℕ) :
    Set (Matrix (Fin (2 * n - 1) × Fin n) (Fin (2 * n - 1) × Fin n) ℂ) :=
  { X | (∀ k l : Fin (2 * n - 1), k ≠ l →
          ∀ i j : Fin n, X (k, i) (l, j) = 0) ∧
        (∀ k : Fin (2 * n - 1), IsToeplitz n (fun i j => X (k, i) (k, j))) }

noncomputable def phiMat (n : ℕ)
    (X : Matrix (Fin (2 * n - 1) × Fin n) (Fin (2 * n - 1) × Fin n) ℂ) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℂ :=
  ∑ k : Fin (2 * n - 1),
    shiftM n ^ ((k : ℕ) + 1) *
      toepPlus n (fun i j => X (k, i) (k, j)) *
      (shiftM n)⁻¹ ^ ((k : ℕ) + 1)

noncomputable def phiAmpl (n p : ℕ)
    (Y : Matrix (Fin p × (Fin (2 * n - 1) × Fin n))
      (Fin p × (Fin (2 * n - 1) × Fin n)) ℂ) :
    Matrix (Fin p × Fin (2 * n - 1)) (Fin p × Fin (2 * n - 1)) ℂ :=
  fun as bt =>
    phiMat n (fun ui vj => Y (as.1, ui) (bt.1, vj)) as.2 bt.2

def cPosSemidef {m : Type*} [Fintype m] (M : Matrix m m ℂ) : Prop :=
  M.IsHermitian ∧ ∀ x : m → ℂ, 0 ≤ (∑ i, star (x i) * M.mulVec x i).re

def phiCompletelyPositive (n : ℕ) : Prop :=
  ∀ (p : ℕ)
    (Y : Matrix (Fin p × (Fin (2 * n - 1) × Fin n))
      (Fin p × (Fin (2 * n - 1) × Fin n)) ℂ),
    (∀ a b : Fin p,
      (fun ui vj => Y (a, ui) (b, vj)) ∈ minTens n) →
    cPosSemidef Y → cPosSemidef (phiAmpl n p Y)

def phiBijective (n : ℕ) : Prop :=
  (∀ X ∈ minTens n, ∀ Y ∈ minTens n, phiMat n X = phiMat n Y → X = Y) ∧
  (∀ M : Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℂ,
    ∃ X ∈ minTens n, phiMat n X = M)

def claim_1 : Prop :=
  ∀ n : ℕ, Nat.Prime (2 * n - 1) →
    phiCompletelyPositive n ∧ phiBijective n

end Audit.A3048s4
