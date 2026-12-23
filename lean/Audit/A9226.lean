import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9226

def claim_1 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ), 1 ≤ r →
    (∀ i, 0 < n i) →
    (∀ i : Fin (r - 1), n ⟨i.val, by omega⟩ ∣ n ⟨i.val + 1, by omega⟩) →
    ∀ (T : (∀ i : Fin r, Fin (n i)) → (∀ i : Fin r, ZMod (n i))),
      (∑ a, T a = 0) ↔
        ∀ t : Fin r, ∑ a, (a t).val • T a t = 0

end Audit.A9226
