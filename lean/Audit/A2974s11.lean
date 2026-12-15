import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s11

def elementCount {m : ℕ} (F : Finset (Finset (Fin m))) (i : Fin m) : ℕ :=
  (F.filter (fun A => i ∈ A)).card

def claim_1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    F.sup id = Finset.univ →
    ∃ p : Equiv.Perm (Fin m),
      ∀ i : Fin m, ∀ j : Fin m, i ≤ j →
        elementCount F (p i) ≥ elementCount F (p j)

end Audit.A2974s11
