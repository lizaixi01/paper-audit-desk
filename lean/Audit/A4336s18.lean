import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s18

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

def oriented (E : V → V → Prop) : Prop := ∀ x y, E x y → ¬E y x

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (E : V → V → Prop), oriented E →
    (herm E).charpoly.roots.map (fun z => -z) = (herm E).charpoly.roots

end Audit.A4336s18
