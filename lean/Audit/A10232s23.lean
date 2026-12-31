import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s23

def l2sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

def supportIn {p : ℕ} (T : Finset (Fin p)) (v : Fin p → ℝ) : Prop :=
  ∀ j, j ∉ T → v j = 0

def matVec {n p : ℕ} (X : Fin n → Fin p → ℝ) (v : Fin p → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, X i j * v j

def hasUnitColumns {n p : ℕ} (X : Fin n → Fin p → ℝ) : Prop :=
  ∀ j, l2sq (fun i => X i j) = 1

def RestrictedBound {n p : ℕ} (X : Fin n → Fin p → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ T : Finset (Fin p), T.card ≤ k → ∀ c : Fin p → ℝ,
    supportIn T c →
      (1 - δ) * l2sq c ≤ l2sq (matVec X c) ∧
      l2sq (matVec X c) ≤ (1 + δ) * l2sq c

noncomputable def delta {n p : ℕ} (X : Fin n → Fin p → ℝ) (k : ℕ) : ℝ :=
  sInf { δ : ℝ | RestrictedBound X k δ }

def claim_1 : Prop :=
  ∀ (n p S : ℕ) (X : Fin n → Fin p → ℝ) (T T' : Finset (Fin p)),
    hasUnitColumns X →
    T.card = S →
    T'.card = S →
    T ∩ T' = ∅ →
    delta X (2 * S) = 1 →
    (∃ h : Fin p → ℝ, h ≠ 0 ∧ supportIn (T ∪ T') h ∧ matVec X h = 0) →
    ∃ h β β' : Fin p → ℝ,
      h ≠ 0 ∧
      h = β - β' ∧
      supportIn T β ∧
      supportIn T' β' ∧
      matVec X h = 0 ∧
      matVec X β = matVec X β'

end Audit.A10232s23
