import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s31

open Finset
open scoped Classical

def generalPosition {K J : Type} [Field K] [Fintype J] [DecidableEq J]
    {k : ℕ} (columns : J → Fin k → K) : Prop :=
  ∀ (I : Finset (Fin k)) (B : Finset J),
    (∃ matchEdge : I ≃ B, ∀ i : I, columns (matchEdge i).val i.val ≠ 0) →
      Function.Bijective (fun a : B → K => fun i : I => ∑ j : B, columns j.val i.val * a j)

noncomputable def supportSet {K S : Type} [Field K] [Fintype S] (v : S → K) : Finset S :=
  univ.filter (fun i => v i ≠ 0)

def supportFamily {K J : Type} [Field K] {k : ℕ} (C : J → Fin k → K) : Set (Finset (Fin k)) :=
  {S | ∃ v ∈ Submodule.span K (Set.range C), supportSet v = S}

noncomputable def reachableSupports {K J : Type} [Field K] [DecidableEq J]
    {k : ℕ} (C : J → Fin k → K) : Set (Finset (Fin k)) :=
  {S | ∃ (B : Finset J) (I : Finset (Fin k)),
    (∀ U ⊆ I, U.card < (B.filter (fun j => ∃ i ∈ U, C j i ≠ 0)).card) ∧
    S = B.biUnion (fun j => supportSet (C j)) \ I}

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (J : Type) [Fintype J] [DecidableEq J]
    (k : ℕ) (columns : J → Fin k → K),
    k + Fintype.card J ≤ Fintype.card K → generalPosition columns →
      supportFamily columns = reachableSupports columns

end Audit.A3759s31
