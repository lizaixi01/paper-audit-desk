import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3382s3

noncomputable def nbd {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (S : Finset V) (u : V) : Finset V :=
  S.filter (fun v => E u v)

noncomputable def antiNbd {V : Type*} [DecidableEq V] (Lset Rset : Finset V)
    (E : V → V → Prop) [DecidableRel E] (S : Finset V) (u : V) : Finset V :=
  S.filter (fun v => decide ((u ∈ Lset ∧ v ∈ Rset) ∨ (u ∈ Rset ∧ v ∈ Lset)) && !decide (E u v))

noncomputable def commonNbd {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (CL PR : Finset V) : Finset V :=
  CL.filter (fun x => decide (∀ v ∈ PR, E v x))

noncomputable def isSBiplex {V : Type*} [DecidableEq V] (Lset Rset : Finset V)
    (E : V → V → Prop) [DecidableRel E] (s : ℕ) (B : Finset V) : Prop :=
  (∀ u ∈ B ∩ Lset, (B ∩ Rset).card - (nbd E (B ∩ Rset) u).card ≤ s) ∧
    (∀ v ∈ B ∩ Rset, (B ∩ Lset).card - (nbd E (B ∩ Lset) v).card ≤ s)

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (Lset Rset : Finset V) (E : V → V → Prop) [DecidableRel E]
    (s : ℕ) (PL PR CL CR : Finset V) (ubL ubR : ℕ),
    Disjoint Lset Rset →
    (∀ u v : V, E u v → E v u) →
    (∀ u v : V, E u v → (u ∈ Lset ∧ v ∈ Rset) ∨ (u ∈ Rset ∧ v ∈ Lset)) →
    0 < s →
    PL ⊆ Lset → PR ⊆ Rset → CL ⊆ Lset → CR ⊆ Rset →
    Disjoint PL CL → Disjoint PR CR →
    ((PR.card = ubR ∨ CR = ∅) →
      ∀ B : Finset V, PL ∪ PR ⊆ B → B ⊆ PL ∪ PR ∪ CL ∪ CR → isSBiplex Lset Rset E s B →
        (B ∩ Lset).card ≤ PL.card + (commonNbd E CL PR).card +
          ∑ u ∈ PR, min (s - (antiNbd Lset Rset E PL u).card)
            (antiNbd Lset Rset E CL u).card) ∧
    ((PL.card = ubL ∨ CL = ∅) →
      ∀ B : Finset V, PL ∪ PR ⊆ B → B ⊆ PL ∪ PR ∪ CL ∪ CR → isSBiplex Lset Rset E s B →
        (B ∩ Rset).card ≤ PR.card + (commonNbd E CR PL).card +
          ∑ u ∈ Lset, min (s - (antiNbd Lset Rset E PR u).card)
            (antiNbd Lset Rset E CR u).card)

end Audit.A3382s3
