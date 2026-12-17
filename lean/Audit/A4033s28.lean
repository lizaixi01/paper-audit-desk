import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s28

def uniformFam (n r : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard r

def isIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def isNonStar (F : Finset (Finset ℕ)) : Prop :=
  F.Nonempty ∧ ∀ z : ℕ, ∃ A ∈ F, z ∉ A

def shiftSet (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

def shiftFam (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image (fun A => if shiftSet i j A ∉ F then shiftSet i j A else A)

def shiftGe2Step (n : ℕ) (F F' : Finset (Finset ℕ)) : Prop :=
  ∃ j i : ℕ, 2 ≤ j ∧ j < i ∧ i ≤ n ∧ F' = shiftFam i j F

def isShiftedGe2 (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ j i : ℕ, 2 ≤ j → j < i → i ≤ n → shiftFam i j F = F

def claim_1 : Prop :=
  ∀ (n r : ℕ), 2 ≤ r → 2 * r < n →
    ∀ (F1 F1' : Finset (Finset ℕ)),
      F1 ⊆ uniformFam n r →
      isIntersecting F1 →
      isNonStar F1 →
      (∀ A ∈ shiftFam 2 1 F1, 1 ∈ A) →
      Relation.ReflTransGen (shiftGe2Step n) F1 F1' →
      isShiftedGe2 n F1' →
      Finset.Icc 2 (r + 1) ∈ F1' ∧ insert 1 (Finset.Icc 3 (r + 1)) ∈ F1'

end Audit.A4033s28
