import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9225

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G],
    (∑ g : G, g = 0) ↔
      (Odd (Fintype.card G) ∨
        ∃ (r : ℕ) (n : Fin r → ℕ),
          2 ≤ r ∧
          (∀ i, 0 < n i) ∧
          Nonempty (G ≃+ (∀ i : Fin r, ZMod (n i))) ∧
          ∃ i : Fin r, i.val + 2 = r ∧ 2 ∣ n i)

end Audit.A9225
