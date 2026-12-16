import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s44

noncomputable def matchingNumber {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  sSup {m : ℕ | ∃ M : Finset (Finset (Fin n)), M ⊆ F ∧
    (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ M.card = m}

noncomputable def fractionalMatchingNumber {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ w : Finset (Fin n) → ℝ,
    (∀ A ∈ F, 0 ≤ w A ∧ w A ≤ 1) ∧
    (∀ i : Fin n, ∑ A ∈ F.filter (fun A => i ∈ A), w A ≤ 1) ∧
    r = ∑ A ∈ F, w A}

def claim_1 : Prop :=
  ∀ (n k : ℕ) (F : Finset (Finset (Fin n))), (∀ A ∈ F, A.card = k) →
    (matchingNumber F : ℝ) ≤ fractionalMatchingNumber F

end Audit.A3526s44
