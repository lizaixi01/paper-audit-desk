import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3587s20

abbrev Ωn (n : ℕ) := Fin n → Fin n → Bool

noncomputable def a (n : ℕ) (ω : Ωn n) (i j : Fin n) : ℝ :=
  if i < j then (if ω i j then 1 else 0)
  else if j < i then (if ω j i then 1 else 0)
  else 0

noncomputable def Ex (n : ℕ) (f : Ωn n → ℝ) : ℝ :=
  (∑ ω : Ωn n, f ω) / (Fintype.card (Ωn n))

def claim_1 : Prop :=
  ∀ (n : ℕ) (i j : Fin n), i < j → ∀ k : ℕ, 1 ≤ k →
    Ex n (fun ω => (a n ω i j) ^ (2 * k)) = 1 / (4 : ℝ) ^ k

end Audit.A3587s20
