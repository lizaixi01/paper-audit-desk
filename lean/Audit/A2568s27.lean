import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s27

noncomputable def paperOperatorNorm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ⨆ v : {v : Fin n → ℂ // ‖v‖ ≤ 1}, ‖T.mulVec v‖

def isDiagonal {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i k : Fin n, i ≠ k → P i k = 0

def isCoordinateProjection {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  isDiagonal P ∧ ∀ i : Fin n, P i i = 0 ∨ P i i = 1

def canBePaved {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) (r : ℕ) : Prop :=
  ∃ P : Fin r → Matrix (Fin n) (Fin n) ℂ,
    (∀ j, isCoordinateProjection (P j)) ∧
    (∑ j, P j = 1) ∧
    (∀ j, paperOperatorNorm (P j * T * P j) ≤ ε * paperOperatorNorm T)

def claim_1 : Prop :=
  ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ),
    0 < ε →
    T.conjTranspose = T →
    (∀ i : Fin n, T i i = 0) →
    canBePaved T ε ⌈(6 / ε) ^ 4⌉₊

end Audit.A2568s27
