import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4063s2

noncomputable def hBlock (x y z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,1,1,1;1,0,x,-y;1,-x,0,z;1,y,-z,0]

def permittedEntry (x : ℂ) : Prop := x = 0 ∨ x = Complex.I ∨ x = -Complex.I

def oppositePair (x y : ℂ) : Prop :=
  (x = Complex.I ∧ y = -Complex.I) ∨ (x = -Complex.I ∧ y = Complex.I)

def claim_1 : Prop :=
  ∀ x y z : ℂ, permittedEntry x → permittedEntry y → permittedEntry z →
    ((hBlock x y z).rank = 2 ↔
      (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ oppositePair y z) ∨
      (y = 0 ∧ oppositePair x z) ∨ (z = 0 ∧ oppositePair x y))

end Audit.A4063s2
