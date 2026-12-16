import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s18

def claim_1 : Prop :=
  ∀ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (φ : α → β),
    ((X ×ˢ Y).filter (fun p => φ p.1 = p.2)).card ^ 2 ≤
      (Y.card : ℕ) * ((X ×ˢ X).filter (fun p => φ p.1 = φ p.2)).card

end Audit.A3254s18
