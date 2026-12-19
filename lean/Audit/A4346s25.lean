import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s25

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ F : Finset (Finset (Fin n)),
    F.card ≤ 2 ^ (n - 1) →
    (∀ A ∈ F, (A.filter (fun i => A.erase i ∉ F)).card ≤ 1) →
    ∃ i : Fin n, 2 * (F.filter (fun A => i ∈ A)).card ≤ F.card

end Audit.A4346s25
