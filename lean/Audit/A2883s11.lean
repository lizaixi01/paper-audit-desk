import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s11

noncomputable def claim_1 : Prop :=
  ∀ r : ℕ, ∃ A : Matrix (Fin (Nat.choose (r + 1) 2)) (Fin (Nat.choose (r + 1) 2)) ℤ,
    (∀ i j, A i j * A j i = if i = j then 1 else 0) ∧
    (A.map (Int.cast : ℤ → ℝ)).rank = r ∧
    (∀ i j, ∃ a b : ℕ, A i j = (Nat.choose a b : ℤ) ∨ A i j = -(Nat.choose a b : ℤ))

end Audit.A2883s11
