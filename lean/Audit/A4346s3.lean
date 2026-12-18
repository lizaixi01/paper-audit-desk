import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s3

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (1 / 2 - c) * (2 : ℝ)^n ≤ (F.card : ℝ) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter fun A => i ∈ A).card

end Audit.A4346s3
