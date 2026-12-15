import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2974s9

def DeletionMap (F : Finset (Finset Nat)) (i : Nat) (A : F) : Finset Nat :=
  (A : Finset Nat) \ {i}

def claim_1 : Prop :=
  ∀ m : Nat, 2 ≤ m →
    ∀ i : Nat, i ∈ Finset.Icc 1 m →
      ∃ F : Finset (Finset Nat),
        F.sup id = Finset.Icc 1 m ∧
        (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
        ¬ Function.Injective (DeletionMap F i)

end Audit.A2974s9
