import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s27

def twoThreeGroupChoices (p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin p) × Finset (Fin p))).filter
    (fun AB => AB.1.card = 2 ∧ AB.2.card = 3 ∧ AB.1 ∩ AB.2 = ∅)).card

def claim_1 : Prop :=
  (∀ p : ℕ,
    twoThreeGroupChoices p = Nat.choose p 2 * Nat.choose (p - 2) 3) ∧
  Asymptotics.IsBigO Filter.atTop
    (fun p : ℕ => (twoThreeGroupChoices p : ℝ))
    (fun p : ℕ => (p : ℝ) ^ 5)

end Audit.A10236s27
