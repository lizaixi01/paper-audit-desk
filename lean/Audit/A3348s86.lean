import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s86

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (p : ℕ) [hp : CharP F p],
  ∀ (D : Finset F),
  let q := Fintype.card F
  let n := D.card
  q ≥ n → n ≥ q - 1 → q > 5 →
  ∀ (k : ℕ), 2 < k → k < q - 3 →
  ∀ (b : F), ∃ (s : Finset F), s ⊆ D ∧ s.card = k + 1 ∧ s.sum id = b

end Audit.A3348s86
