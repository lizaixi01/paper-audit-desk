import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s40

open Finset

def familyH (n r z : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((((Icc 1 n).powersetCard r).filter (fun A => z ∈ A)).filter
    (fun A => (A ∩ X).Nonempty))

def classH (X : Finset ℕ) (z i : ℕ) : Fin 3 :=
  if i = z then 2 else if i ∈ X then 1 else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → 2*r < n → ∀ z ∈ Icc 1 n, ∀ X ∈ (Icc 1 n).powersetCard r,
    z ∉ X → ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, j < i → classH X z i ≠ classH X z j →
      UV.compression ({j} : Finset ℕ) {i} (familyH n r z X) =
        familyH n r (Equiv.swap i j z) (X.image (Equiv.swap i j))

end Audit.A3081s40
