import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s37

def paperSetShift (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

def paperFamilyShift (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image fun A => if paperSetShift i j A ∈ F then A else paperSetShift i j A

def paperIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def paperHM (n r z : ℕ) (X : Finset ℕ) : Finset (Finset ℕ) :=
  insert X ((Finset.powersetCard r (Finset.Icc 1 n)).filter
    fun A => z ∈ A ∧ (A ∩ X).card ≠ 0)

def claim_1 : Prop :=
  ∀ (n r i j z : ℕ) (X : Finset ℕ) (G' : Finset (Finset ℕ)),
    2 ≤ r → 2 * r < n →
    X ⊆ Finset.Icc 1 n → X.card = r → z ∈ Finset.Icc 1 n → z ∉ X →
    i ∈ X → j = z →
    G' ⊆ Finset.powersetCard r (Finset.Icc 1 n) → paperIntersecting G' →
    paperFamilyShift i j G' = paperHM n r z X → G' ≠ paperHM n r z X →
    let X' := insert i (X.erase j)
    G' = paperHM n r i X' ∧
    (∃ (c : ℕ) (B : Finset ℕ), c ∈ Finset.Icc 1 n ∧ B ⊆ Finset.Icc 1 n ∧
      B.card = r ∧ c ∉ B ∧ G' = paperHM n r c B)

end Audit.A4033s37
