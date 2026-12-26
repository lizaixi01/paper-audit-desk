import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9810s2

open Finset

def layer (n k : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard k

def disjointLayer {n : ℕ} (k : ℕ) (B : Finset (Finset (Fin n))) :=
  (layer n k).filter (fun a => ∃ b ∈ B, Disjoint a b)

def claim_1 : Prop :=
  ∀ (n k l r : ℕ) (A B : Finset (Finset (Fin n))),
    0 < k → 1 ≤ r → r ≤ l → k + l < n →
    A ⊆ layer n k → B ⊆ layer n l →
    (∀ a ∈ A, ∀ b ∈ B, (a ∩ b).Nonempty) →
    A.card = n.choose k - (n-r).choose k →
    B.card = (n-r).choose (l-r) →
    (disjointLayer k B).card = (n-r).choose k ∧
      ∃ R ∈ layer n r,
        B = (layer n l).filter (fun b => R ⊆ b) ∧
        A = layer n k \ disjointLayer k B ∧
        A = (layer n k).filter (fun a => (a ∩ R).Nonempty)

end Audit.A9810s2
