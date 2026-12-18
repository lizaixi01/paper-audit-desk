import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s18

open Finset
open scoped Classical

def rootedNegative {n : ℕ} (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ A, f A = -1 → ∃ i ∈ A, ∀ B, i ∈ B → B ⊆ A → f B = -1

noncomputable def positives {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  univ.filter (fun A => i ∉ A ∧ f A = -1 ∧ f (insert i A) = 1)

noncomputable def positiveInfluence {n : ℕ} (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ i : Fin n, 2 * ((positives f i).card : ℝ) / (2 : ℝ)^n

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ f : Finset (Fin n) → ℝ,
    (∀ A, f A = -1 ∨ f A = 1) → rootedNegative f → positiveInfluence f ≤ 1

end Audit.A4346s18
