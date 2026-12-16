import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3624s16

def rSubsets (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = r)

def star (n r : ℕ) (x : Fin n) : Finset (Finset (Fin n)) :=
  (rSubsets n r).filter (fun A => x ∈ A)

def familyAt (n r : ℕ) (A : Finset (Finset (Fin n))) (x : Fin n) :
    Finset (Finset (Fin n)) :=
  A ∩ star n r x

def claim_1 : Prop :=
  ∀ (n r : ℕ) (A : Finset (Finset (Fin n))),
    n ≥ r →
    A ⊆ rSubsets n r →
    (∑ x : Fin n, (familyAt n r A x).card) = r * A.card

end Audit.A3624s16
