import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.TypeTags.Basic

set_option autoImplicit false

namespace Audit.A1993

def wordLength (g : FreeGroup Bool) : Nat := g.toWord.length

def conjugate (g z : FreeGroup Bool) : Prop := ∃ h : FreeGroup Bool, h⁻¹*g*h = z

def minimumConjugate (g z : FreeGroup Bool) : Prop :=
  conjugate g z ∧ ∀ y, conjugate g y → wordLength z ≤ wordLength y

def claim_1 : Prop := ∀ g : FreeGroup Bool, ∃! z, minimumConjugate g z

end Audit.A1993
