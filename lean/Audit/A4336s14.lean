import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s14

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

def arcsAB (a b : ℕ) : (Fin a ⊕ Fin a ⊕ Fin b) → (Fin a ⊕ Fin a ⊕ Fin b) → Prop
  | .inl j, .inr (.inl k) => j = k
  | .inr (.inl k), .inl j => j = k
  | .inl _, .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

def claim_1 : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    let d := Real.sqrt (1 + 8 * (a : ℝ) * (b : ℝ))
    (herm (arcsAB a b)).charpoly.roots =
      ({((-1 + d) / 2 : ℂ),((-1 - d) / 2 : ℂ)} : Multiset ℂ) +
      Multiset.replicate a 1 + Multiset.replicate (b - 1) 0 +
      Multiset.replicate (a - 1) (-1)

end Audit.A4336s14
