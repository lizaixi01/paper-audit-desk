import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s26

-- The interval from 0 to b is a chain indexed by 0, a, b.
def f0 : Fin 3 → Fin 3 := ![0,0,1]

def claim_1 : Prop :=
  (∀ x, f0 x ≤ x) ∧
  (∀ x, f0 (f0 x) = f0 x) ∧
  (∀ S : Finset (Fin 3), S.Nonempty → f0 (S.sup id) = S.sup f0) ∧
  let I := Finset.univ.image f0
  (∀ x ∈ I, ∀ y ∈ I, min x y ∈ I ∧ max x y ∈ I) ∧
  (∀ x ∈ I, ∀ S : Finset (Fin 3), S ⊆ I → S.Nonempty →
    S.sup id ∈ I ∧ min x (S.sup id) = S.sup (fun s => min x s))

end Audit.A4765s26
