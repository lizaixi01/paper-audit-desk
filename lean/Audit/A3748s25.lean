import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s25

open Finset
open scoped Classical

private def generalPosition {K J : Type} [Field K] [Fintype J] [DecidableEq J]
    {k : ℕ} (columns : J → Fin k → K) : Prop :=
  ∀ (I : Finset (Fin k)) (B : Finset J),
    (∃ matchEdge : I ≃ B, ∀ i : I, columns (matchEdge i).val i.val ≠ 0) →
      Function.Bijective (fun a : B → K => fun i : I => ∑ j : B, columns j.val i.val * a j)

private noncomputable def supportSet {K S : Type} [Field K] [Fintype S] (v : S → K) : Finset S :=
  univ.filter (fun i => v i ≠ 0)

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (J : Type) [Fintype J] [DecidableEq J]
    (k : ℕ) (columns : J → Fin k → K), generalPosition columns →
      ∀ (B : Finset J) (a : J → K) (erased : Finset (Fin k)),
        (∀ j : J, j ∈ B ↔ a j ≠ 0) →
        erased = (B.biUnion (fun j => supportSet (columns j))) \ supportSet (∑ j, a j • columns j) →
        ∀ T ⊆ erased, T.card < (B.filter fun j => ∃ i ∈ T, columns j i ≠ 0).card

end Audit.A3748s25
