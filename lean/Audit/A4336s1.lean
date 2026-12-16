import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s1

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : V → V → Prop),
    (∀ x, ¬ E x x) →
    (∀ z ∈ (herm E).charpoly.roots, z.im = 0) ∧
    ∃ (Q : Matrix V V ℂ) (d : V → ℝ),
      Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      (∀ i, (herm E).mulVec (fun j => Q j i) = (d i : ℂ) • (fun j => Q j i)) ∧
      Qᴴ * herm E * Q = diagonal (fun i => (d i : ℂ))

end Audit.A4336s1
