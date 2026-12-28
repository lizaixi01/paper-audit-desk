import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s13

def IsLinear {V : Type} [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  ∀ (e f : Finset V), e ∈ E → f ∈ E → e ≠ f → (e ∩ f).card ≤ 1

def hypergraphNeighbours {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  E.filter (fun f => f ≠ e ∧ (e ∩ f).card ≠ 0)

def UsefulPair {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (n : ℕ) (e f : Finset V) : Prop :=
  e ∈ E ∧ f ∈ E ∧ e ≠ f ∧ (e ∩ f).card ≠ 0 ∧
    (hypergraphNeighbours E e ∩ hypergraphNeighbours E f).card + 2 ≤ n

def ProperEdgeColouring {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ)
    (φ : {e : Finset V // e ∈ E} → Fin k) : Prop :=
  ∀ e f : {e : Finset V // e ∈ E},
    e ≠ f → (e.val ∩ f.val).card ≠ 0 → φ e ≠ φ f

def AtMostTwoEdgesPerColour {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ)
    (φ : {e : Finset V // e ∈ E} → Fin k) : Prop :=
  ∀ c : Fin k, (E.attach.filter (fun e => φ e = c)).card ≤ 2

def HasBoundedProperEdgeColouring {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ φ : {e : Finset V // e ∈ E} → Fin k,
    ProperEdgeColouring E k φ ∧ AtMostTwoEdgesPerColour E k φ

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ E : Finset (Finset V),
      IsLinear E →
      n ≤ E.card →
      ∀ e : Fin (E.card - n) × Fin 2 → Finset V,
        (∀ i, e i ∈ E) →
        Function.Injective e →
        (∀ i j, i ≠ j → (e i ∩ e j).card ≠ 0) →
        (∀ i : Fin (E.card - n),
          UsefulPair E n (e (i, (0 : Fin 2))) (e (i, (1 : Fin 2)))) →
        HasBoundedProperEdgeColouring E n

end Audit.A3635s13
