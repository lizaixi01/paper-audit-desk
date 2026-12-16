import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3382s3

def bpNeighbors {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (S : Finset V) (u : V) : Finset V :=
  S.filter (fun v => E u v)

def bpAntiNeighbors {V : Type*} [DecidableEq V] (L R : Finset V) (E : V → V → Prop)
    [DecidableRel E] (S : Finset V) (u : V) : Finset V :=
  S.filter (fun v => ((u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) ∧ ¬ E u v)

def bpIsBiplex {V : Type*} [DecidableEq V] (L R : Finset V) (E : V → V → Prop)
    [DecidableRel E] (s : ℕ) (B : Finset V) : Prop :=
  (∀ u ∈ B.filter (· ∈ L),
    ((B.filter (· ∈ R)).card - (bpNeighbors E (B.filter (· ∈ R)) u).card) ≤ s) ∧
  (∀ v ∈ B.filter (· ∈ R),
    ((B.filter (· ∈ L)).card - (bpNeighbors E (B.filter (· ∈ L)) v).card) ≤ s)

def bpInterNeighbors {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]
    (P S : Finset V) : Finset V :=
  S.filter (fun x => ∀ v ∈ P, E v x)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (L R : Finset V) (E : V → V → Prop) [DecidableRel E]
    (s : ℕ) (P C : Finset V) (ubL ubR : ℕ),
    Disjoint L R →
    (∀ u v, E u v → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)) →
    (∀ u v, E u v → E v u) →
    0 < s →
    P ⊆ L ∪ R →
    C ⊆ L ∪ R →
    Disjoint P C →
    (∀ B : Finset V, P ⊆ B → B ⊆ P ∪ C → bpIsBiplex L R E s B →
      (B.filter (· ∈ L)).card ≤ ubL) →
    (∀ B : Finset V, P ⊆ B → B ⊆ P ∪ C → bpIsBiplex L R E s B →
      (B.filter (· ∈ R)).card ≤ ubR) →
    ((((P.filter (· ∈ R)).card = ubR ∨ C.filter (· ∈ R) = ∅) →
      ∀ B : Finset V, P ⊆ B → B ⊆ P ∪ C → bpIsBiplex L R E s B →
        (B.filter (· ∈ L)).card ≤
          (P.filter (· ∈ L)).card +
          (bpInterNeighbors E (P.filter (· ∈ R)) (C.filter (· ∈ L))).card +
          ∑ u ∈ P.filter (· ∈ R),
            min (s - (bpAntiNeighbors L R E (P.filter (· ∈ L)) u).card)
              (bpAntiNeighbors L R E (C.filter (· ∈ L)) u).card) ∧
    (((P.filter (· ∈ L)).card = ubL ∨ C.filter (· ∈ L) = ∅) →
      ∀ B : Finset V, P ⊆ B → B ⊆ P ∪ C → bpIsBiplex L R E s B →
        (B.filter (· ∈ R)).card ≤
          (P.filter (· ∈ R)).card +
          (bpInterNeighbors E (P.filter (· ∈ L)) (C.filter (· ∈ R))).card +
          ∑ u ∈ L,
            min (s - (bpAntiNeighbors L R E (P.filter (· ∈ R)) u).card)
              (bpAntiNeighbors L R E (C.filter (· ∈ R)) u).card))

end Audit.A3382s3
