import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s24

open Finset

def familyK (n : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 n).powersetCard 3).filter (fun A => 2 ≤ (A ∩ X).card)

def classK (X : Finset ℕ) (i : ℕ) : Fin 2 := if i ∈ X then 1 else 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ), 6 < n → ∀ X ∈ (Icc 1 n).powersetCard 3,
    ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, j < i → classK X i ≠ classK X j →
      UV.compression ({j} : Finset ℕ) {i} (familyK n X) =
        familyK n (X.image (Equiv.swap i j))

end Audit.A3081s24
