import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9805s1

open Finset
variable {n : ℕ}

def leftSet (i j : Fin n) (A : Finset (Fin n)) :=
  if j ∈ A ∧ i ∉ A then insert i (A.erase j) else A

def shiftFamily (i j : Fin n) (F : Finset (Finset (Fin n))) :=
  F.image (leftSet i j) ∪ F.filter (fun A => leftSet i j A ∈ F)

def degAt (F : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  (F.filter (fun A => i ∈ A)).card

def diversity (F : Finset (Finset (Fin n))) : ℤ :=
  (F.card : ℤ) - (univ.sup (degAt F) : ℕ)

def claim_1 : Prop :=
  ∀ n k : ℕ, 0 < k → 2 * k < n →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) →
      (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
      ∀ i j : Fin n, i < j → degAt F j ≤ degAt F i →
        diversity F - diversity (shiftFamily i j F) ≤
          ((if 2 ≤ k then Nat.choose (n-3) (k-2) else 0 : ℕ) : ℤ)

end Audit.A9805s1
