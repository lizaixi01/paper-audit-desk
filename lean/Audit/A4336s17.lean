import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s17

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

noncomputable def rad [Fintype V] (H : Matrix V V ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z ∈ H.charpoly.roots, ‖z‖ = r}

noncomputable def hm (a b : V → V → ℕ) : Matrix V V ℂ :=
  fun x y => (a x y : ℂ) + (b x y : ℂ) * Complex.I - (b y x : ℂ) * Complex.I

noncomputable def adj (a b : V → V → ℕ) : Matrix V V ℂ :=
  fun x y => (a x y : ℂ) + (b x y : ℂ) + (b y x : ℂ)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (a b : V → V → ℕ),
    (∀ x y, a x y = a y x) → (∀ x, a x x = 0 ∧ b x x = 0) →
    (∀ x y, b x y = 0 ∨ b y x = 0) →
    rad (hm a b) ≤ rad (adj a b)

end Audit.A4336s17
