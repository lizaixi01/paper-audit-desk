import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s19

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

def necklace (n : ℕ) : (Fin (2*n) ⊕ Fin n) → (Fin (2*n) ⊕ Fin n) → Prop
  | .inl j, .inl k => k.val = (j.val+1) % (2*n)
  | .inl j, .inr k => j.val = 2*k.val ∨ j.val = (2*k.val+2) % (2*n)
  | _, _ => False

def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (herm (necklace n))^3 = (4 : ℕ) • herm (necklace n)

end Audit.A4336s19
