import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9154

def elementaryPowerSymmetric (F : Type) [Field F] (x : F) (n i : ℕ) : F :=
  ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = i),
    ∏ j ∈ s, x ^ j.val

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] (x : F) (n i : ℕ),
    0 < n → 1 ≤ i → i ≤ n →
    (∀ j ∈ Finset.range n, 1 - x ^ (j + 1) ≠ 0) →
    elementaryPowerSymmetric F x n i =
      x ^ (i * (i - 1) / 2) *
        ∏ j ∈ Finset.range i,
          (1 - x ^ (n - i + j + 1)) / (1 - x ^ (j + 1))

end Audit.A9154
