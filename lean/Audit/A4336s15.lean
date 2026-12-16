import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s15

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

def cartE (E : V → V → Prop) (F : W → W → Prop) (x y : V × W) :=
  (E x.1 y.1 ∧ x.2 = y.2) ∨ (F x.2 y.2 ∧ x.1 = y.1)

def claim_1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (E : V → V → Prop) (F : W → W → Prop),
    (∀ x, ¬ E x x) → (∀ y, ¬ F y y) →
    (herm (cartE E F)).charpoly.roots =
      (herm E).charpoly.roots.bind fun x => (herm F).charpoly.roots.map fun y => x + y

end Audit.A4336s15
