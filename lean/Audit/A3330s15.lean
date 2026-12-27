import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3330s15

structure Hypergraph (V : Type*) where
  vertices : Finset V
  edges : Finset (Finset V)

def IsRGraph {V : Type*} (k : ℕ) (H : Hypergraph V) : Prop :=
  ∀ e ∈ H.edges, e ⊆ H.vertices ∧ e.card = k

def IsIndependent {V : Type*} (H : Hypergraph V) (Z : Finset V) : Prop :=
  Z ⊆ H.vertices ∧ ∀ e ∈ H.edges, ¬ e ⊆ Z

noncomputable def independenceNumber {V : Type*} [DecidableEq V] (H : Hypergraph V) : ℕ :=
  letI := Classical.propDecidable
  Finset.sup (H.vertices.powerset.filter (fun Z => IsIndependent H Z)) (fun Z => Z.card)

def claim_1 : Prop :=
  ∀ {V : Type*} [DecidableEq V] (r n : ℕ) (H H' : Hypergraph V),
    2 ≤ r →
    H.vertices.card = n →
    IsRGraph (r + 1) H →
    H'.vertices = H.vertices →
    IsRGraph (r + 1) H' →
    H'.edges ⊆ H.edges →
    independenceNumber H ≤ independenceNumber H'

end Audit.A3330s15
