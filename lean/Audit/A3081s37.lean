import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3081s37

open Finset

def familyH (n r z : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((((Icc 1 n).powersetCard r).filter (fun A => z ∈ A)).filter
    (fun A => (A ∩ X).Nonempty))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n r i j : ℕ) (X : Finset ℕ) (F : Finset (Finset ℕ)),
    2 ≤ r → 2*r < n → j ∈ Icc 1 n → i ∈ Icc 1 n → j < i →
    X ∈ (Icc 1 n).powersetCard r → j ∉ X → i ∈ X →
    F ⊆ (Icc 1 n).powersetCard r →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    UV.compression ({j} : Finset ℕ) {i} F = familyH n r j X →
    F ≠ familyH n r j X →
    F = familyH n r i (insert i (X.erase j))

end Audit.A3081s37
