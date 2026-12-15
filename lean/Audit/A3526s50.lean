import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s50

def matching {V : Type*} [DecidableEq V] (M : Finset (Finset V)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

def degree {V : Type*} [DecidableEq V] [Fintype V]
    (H : Finset (Finset V)) (v : V) : ℕ :=
  (H.filter (fun A => v ∈ A)).card

def maxDegree {V : Type*} [DecidableEq V] [Fintype V]
    (H : Finset (Finset V)) : ℕ :=
  Finset.univ.sup (degree H)

def codegree {V : Type*} [DecidableEq V] [Fintype V]
    (H : Finset (Finset V)) (u v : V) : ℕ :=
  (H.filter (fun A => u ∈ A ∧ v ∈ A)).card

def partitionedIntoMatchings {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (t : ℕ) : Prop :=
  ∃ Ms : Finset (Finset (Finset V)),
    Ms.card = t ∧
    (∀ M ∈ Ms, M ⊆ H) ∧
    (∀ M ∈ Ms, matching M) ∧
    Ms.biUnion id = H

def claim_1 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ →
    ∃ (n₀ : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (n r : ℕ) (V : Type*) [Fintype V] [DecidableEq V],
        Fintype.card V = n →
        ∀ (H : Finset (Finset V)),
          (∀ A ∈ H, A.card = r) →
          n₀ ≤ n →
          (∀ v : V,
            (1 - ε) * (maxDegree H : ℝ) ≤ (degree H v : ℝ)) →
          (∀ u v : V,
            (codegree H u v : ℝ) ≤ ε * (maxDegree H : ℝ)) →
          ∃ t : ℕ,
            (t : ℝ) = (1 + δ) * (maxDegree H : ℝ) ∧
            partitionedIntoMatchings H t

end Audit.A3526s50
