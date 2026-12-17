import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s1

def paperSetShift (i j : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if i ∈ A ∧ j ∉ A then insert j (A.erase i) else A

def paperFamilyShift (i j : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.image fun A => if paperSetShift i j A ∈ F then A else paperSetShift i j A

def paperIntersecting (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

def claim_1 : Prop :=
  ∀ (n i j : ℕ) (A : Finset ℕ) (F : Finset (Finset ℕ)),
    i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n →
    A ⊆ Finset.Icc 1 n → F ⊆ (Finset.Icc 1 n).powerset →
    (paperSetShift i j A).card = A.card ∧
    (paperFamilyShift i j F).card = F.card ∧
    (paperIntersecting F → paperIntersecting (paperFamilyShift i j F))

end Audit.A4033s1
