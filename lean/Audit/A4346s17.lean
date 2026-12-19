import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s17

-- Identify a function with its family of negative inputs.
def rootedFamily {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i ∈ A, ∀ B : Finset (Fin n), B ⊆ A → i ∈ B → B ∈ F

noncomputable def constantTerm {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  1 - 2 * (F.card : ℝ) / (2 : ℝ)^n

-- Positive edges enter the family on inserting a coordinate, as in Sections 3 and 6.
noncomputable def positiveInf {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  (∑ i : Fin n, ((F.filter (fun A => i ∈ A ∧ A.erase i ∉ F)).card : ℝ)) /
    (2 : ℝ)^(n - 1)

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ F : Finset (Finset (Fin n)),
    rootedFamily F → constantTerm F < -(1 / 2 : ℝ) → positiveInf F < 1

end Audit.A4346s17
