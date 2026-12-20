import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8968

def claim_1 : Prop :=
  ∀ (m n k : ℕ) (G : Fin m → Fin n → ZMod 2),
    k ≤ m →
    0 < k →
    m - k < 3 →
    (∀ i, (∑ j : Fin n, G i j) = if i.val < k then 1 else 0) →
    (∀ i i', i ≠ i' → (∑ j : Fin n, G i j * G i' j) = 0) →
    (∀ i i' i'', i ≠ i' → i ≠ i'' → i' ≠ i'' →
      (∑ j : Fin n, G i j * G i' j * G i'' j) = 0) →
    (∀ j, ∃ i, G i j ≠ 0) →
    ∃ j, ∀ i, k ≤ i.val → G i j = 0

end Audit.A8968
