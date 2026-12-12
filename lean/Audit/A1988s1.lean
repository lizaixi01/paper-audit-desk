import Mathlib

set_option autoImplicit false

namespace Audit.A1988s1

def claim_1 : Prop :=
  ∀ r : ℕ, ∃ G : SimpleGraph (Fin (2 * (r + 1))),
    ∃ v : Fin (2 * r) → Fin (2 * (r + 1)),
      Function.Injective v ∧
      Function.Surjective v ∧
      (∀ i : Fin (2 * r), ∀ hi : i.val + 1 < 2 * r,
        G.Adj (v i) (v ⟨i.val + 1, hi⟩)) ∧
      Nat.card ↥G.edgeSet + 1 = 2 * (r + 1) + r

end Audit.A1988s1
