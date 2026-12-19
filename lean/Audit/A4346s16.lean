import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s16

-- Identify a function with its family of negative inputs.
def rootedFamily {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∃ i ∈ A, ∀ B : Finset (Fin n), B ⊆ A → i ∈ B → B ∈ F

noncomputable def constantTerm {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  1 - 2 * (F.card : ℝ) / (2 : ℝ)^n

-- Positive edges enter the family on inserting a coordinate, as in Sections 3 and 6.
noncomputable def positiveInf {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  (∑ i : Fin n, ((F.filter (fun A => i ∈ A ∧ A.erase i ∉ F)).card : ℝ)) /
    (2 : ℝ)^(n - 1)

noncomputable def negativeInf {n : ℕ} (F : Finset (Finset (Fin n))) : ℝ :=
  (∑ i : Fin n, ((F.filter (fun A => i ∉ A ∧ insert i A ∉ F)).card : ℝ)) /
    (2 : ℝ)^(n - 1)

def claim_1 : Prop :=
  ∀ n k : ℕ, k < n →
    let C := (Finset.univ : Finset (Finset (Fin n))).filter
      (fun A => ∃ i ∈ A, i.val < k)
    rootedFamily C ∧ constantTerm C = -(1 - 1 / (2 : ℝ)^k) ∧
      positiveInf C = positiveInf C + negativeInf C ∧
      positiveInf C + negativeInf C = ((k : ℝ) + 1) / (2 : ℝ)^k

end Audit.A4346s16
