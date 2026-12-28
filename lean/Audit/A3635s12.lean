import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s12

def LinearEdgeSet {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

def MatchingInComplementLineGraph {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (N : Finset (Finset (Finset V))) : Prop :=
  (∀ p ∈ N, p.card = 2 ∧ p ⊆ E ∧
    ∀ e ∈ p, ∀ f ∈ p, e ≠ f → e ∩ f = ∅) ∧
  (∀ p ∈ N, ∀ q ∈ N, p ≠ q → p ∩ q = ∅)

def ProperEdgeColouringAtMostTwo {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (n : ℕ) : Prop :=
  ∃ φ : {e : Finset V // e ∈ E} → Fin n,
    (∀ e f : {e : Finset V // e ∈ E},
      e ≠ f → e.val ∩ f.val ≠ ∅ → φ e ≠ φ f) ∧
    (∀ c : Fin n,
      (E.attach.filter (fun e : {e : Finset V // e ∈ E} => φ e = c)).card ≤ 2)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ),
    Fintype.card V = n →
    ∀ E : Finset (Finset V),
      LinearEdgeSet E →
      ∀ N : Finset (Finset (Finset V)),
        MatchingInComplementLineGraph E N →
        N.card + n = E.card →
        ProperEdgeColouringAtMostTwo E n

end Audit.A3635s12
