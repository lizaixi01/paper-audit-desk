import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s1

def claim_1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (V : Type) [Fintype V],
      Fintype.card V = n →
      ∀ (G : Fin n → SimpleGraph V),
        (∀ (i : Fin n) (v : V),
          n ≤ 2 * Nat.card ({w : V // (G i).Adj v w})) →
        ∃ (p : ZMod n ≃ V) (c : ZMod n ≃ Fin n),
          ∀ i : ZMod n, (G (c i)).Adj (p i) (p (i + 1))

end Audit.A2897s1
