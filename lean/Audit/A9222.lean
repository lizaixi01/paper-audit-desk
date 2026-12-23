import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9222

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Fintype G],
    (∑ g : G, g = 0) ↔
      (Odd (Fintype.card G) ∨
        ∃ (r : ℕ) (n : Fin r → ℕ),
          ∃ hr : 2 ≤ r,
            (∀ i, 0 < n i) ∧
            (∀ i : Fin (r - 1),
              n ⟨i.val, by omega⟩ ∣ n ⟨i.val + 1, by omega⟩) ∧
            Nonempty (G ≃+ (∀ i : Fin r, ZMod (n i))) ∧
            2 ∣ n ⟨r - 2, by omega⟩)

end Audit.A9222
