import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s1

def arxSide {A B : Type} : A ⊕ B → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

def arxIsIndependentRel {V : Type} (R : V → V → Prop) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ R u v

def arxIsIndependent {V : Type} (G : SimpleGraph V) (I : Finset V) : Prop :=
  arxIsIndependentRel G.Adj I

noncomputable def arxDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun w : V => G.Adj v w)).card

noncomputable def arxIndepPartition {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset V).powerset).sum (fun I : Finset V =>
    if arxIsIndependent G I then lam ^ I.card else 0)

noncomputable def arxIndepWeighted {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset V).powerset).sum (fun I : Finset V =>
    if arxIsIndependent G I then (I.card : ℝ) * lam ^ I.card else 0)

noncomputable def arxOccupancy {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * (arxIndepWeighted G lam / arxIndepPartition G lam)

noncomputable def arxIsDRegular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, arxDegree G v = d

def arxKddRel (d : ℕ) : Fin d ⊕ Fin d → Fin d ⊕ Fin d → Prop :=
  fun x y => arxSide x ≠ arxSide y

noncomputable def arxKddPartition (d : ℕ) (lam : ℝ) : ℝ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (Fin d ⊕ Fin d)).powerset).sum (fun I =>
    if arxIsIndependentRel (arxKddRel d) I then lam ^ I.card else 0)

noncomputable def arxKddWeighted (d : ℕ) (lam : ℝ) : ℝ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (Fin d ⊕ Fin d)).powerset).sum (fun I =>
    if arxIsIndependentRel (arxKddRel d) I then (I.card : ℝ) * lam ^ I.card else 0)

noncomputable def arxKddOccupancy (d : ℕ) (lam : ℝ) : ℝ :=
  (1 / (Fintype.card (Fin d ⊕ Fin d) : ℝ)) *
    (arxKddWeighted d lam / arxKddPartition d lam)

def arxIsCopyKdd {V : Type} [DecidableEq V]
    (d : ℕ) (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ A B : Finset V,
    A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A ∪ B = S ∧
    A.card = d ∧ B.card = d ∧
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

def arxIsUnionCopiesKdd {V : Type} [DecidableEq V]
    (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ blocks : Finset (Finset V),
    (∀ S ∈ blocks, arxIsCopyKdd d G S) ∧
    (∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint S T) ∧
    (∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) ∧
    (∀ v : V, ∃ S ∈ blocks, v ∈ S)

def claim_1 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      arxIsDRegular G d →
      ∀ lam : ℝ, 0 < lam →
        arxOccupancy G lam ≤ arxKddOccupancy d lam ∧
        arxKddOccupancy d lam = lam * (1 + lam) ^ (d - 1) / (2 * (1 + lam) ^ d - 1) ∧
        (arxOccupancy G lam = arxKddOccupancy d lam → arxIsUnionCopiesKdd d G)

end Audit.A3234s1
