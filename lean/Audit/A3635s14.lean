import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s14

def IsLinear {V : Type} [DecidableEq V] (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → (e ∩ f).card ≤ 1

def edgeNeighbours {V : Type} [DecidableEq V] (H : Finset (Finset V)) (e : Finset V) :
    Finset (Finset V) :=
  H.filter (fun g => g ≠ e ∧ (g ∩ e) ≠ ∅)

def UsefulPair {V : Type} [DecidableEq V] (n : ℕ) (H : Finset (Finset V))
    (e f : Finset V) : Prop :=
  e ≠ f ∧ (e ∩ f) ≠ ∅ ∧
    (edgeNeighbours H e ∩ edgeNeighbours H f).card + 2 ≤ n

def IsProperColouringAtMostTwo {V : Type} [DecidableEq V] (H : Finset (Finset V))
    (n : ℕ) (col : {e // e ∈ H} → Fin n) : Prop :=
  (∀ e f : {e // e ∈ H}, e ≠ f → (e.1 ∩ f.1) ≠ ∅ → col e ≠ col f) ∧
  (∀ c : Fin n, (H.attach.filter (fun e => col e = c)).card ≤ 2)

def HasProperEdgeColouringAtMostTwo {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (n : ℕ) : Prop :=
  ∃ col : {e // e ∈ H} → Fin n, IsProperColouringAtMostTwo H n col

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (H A B : Finset (Finset V)),
    Fintype.card V = n →
    IsLinear H →
    A ∪ B = H →
    A ∩ B = ∅ →
    ((A.card : ℚ) + (B.card : ℚ) - (n : ℚ) ≤ (A.card : ℚ) / 4) →
    (∀ e ∈ A, ∀ f ∈ A, e ≠ f → (e ∩ f) ≠ ∅ → UsefulPair n H e f) →
    HasProperEdgeColouringAtMostTwo H n

end Audit.A3635s14
