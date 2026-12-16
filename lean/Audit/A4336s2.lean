import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s2

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (∀ x, ¬ E x x) → ∀ u : V, (herm E ^ 2) u u =
      ((univ.filter (fun v => E u v ∨ E v u)).card : ℂ)

end Audit.A4336s2
