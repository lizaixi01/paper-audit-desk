import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s51

noncomputable def colVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : Fin n → ℝ :=
  fun i => X i j

def isStandardizedDesign {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∀ j : Fin p, ∑ i : Fin n, X i j = 0) ∧
  (∃ norm2 : ℝ, 0 < norm2 ∧ ∀ j : Fin p, ∑ i : Fin n, (X i j) ^ 2 = norm2)

noncomputable def projResidual {n : ℕ} (r col : Fin n → ℝ) : Fin n → ℝ :=
  r - ((dotProduct col r / dotProduct col col) • col)

def isSingleVarIsisStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (avail : Finset (Fin p)) (r : Fin n → ℝ)
    (chosen : Fin p) (rNext : Fin n → ℝ) : Prop :=
  chosen ∈ avail ∧
  (∀ j ∈ avail, |dotProduct (colVec X j) r| ≤ |dotProduct (colVec X chosen) r|) ∧
  rNext = projResidual r (colVec X chosen)

def isMatchingPursuitStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (avail : Finset (Fin p)) (r : Fin n → ℝ)
    (chosen : Fin p) (rNext : Fin n → ℝ) : Prop :=
  chosen ∈ avail ∧
  (let dict : Fin p → Fin n → ℝ :=
    fun j => (Real.sqrt (dotProduct (colVec X j) (colVec X j)))⁻¹ • colVec X j
   ∀ j ∈ avail, |dotProduct (dict j) r| ≤ |dotProduct (dict chosen) r|) ∧
  rNext = r - (dotProduct ((Real.sqrt (dotProduct (colVec X chosen) (colVec X chosen)))⁻¹ • colVec X chosen) r •
    ((Real.sqrt (dotProduct (colVec X chosen) (colVec X chosen)))⁻¹ • colVec X chosen))

def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ),
    isStandardizedDesign X →
    ∀ (L : ℕ) (seq : Fin L → Fin p) (res : Fin (L + 1) → Fin n → ℝ),
      res 0 = y →
      Function.Injective seq →
      ((∀ m : Fin L,
          let avail : Finset (Fin p) :=
            Finset.univ \ (Finset.univ.filter (fun k : Fin L => k.1 < m.1)).image seq
          isSingleVarIsisStep X avail (res ⟨m.1, Nat.lt_succ_of_lt m.2⟩)
            (seq m) (res ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩)) ↔
        (∀ m : Fin L,
          let avail : Finset (Fin p) :=
            Finset.univ \ (Finset.univ.filter (fun k : Fin L => k.1 < m.1)).image seq
          isMatchingPursuitStep X avail (res ⟨m.1, Nat.lt_succ_of_lt m.2⟩)
            (seq m) (res ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩)))

end Audit.A10236s51
