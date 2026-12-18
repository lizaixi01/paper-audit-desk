import Mathlib.Data.Finset.Lattice.Union

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4346s8

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : Finset (Finset (Fin n))),
    (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) ↔
    (∀ A : Finset (Fin n), A ∉ G → ∃ i ∈ A,
      ∀ B : Finset (Fin n), i ∈ B → B ⊆ A → B ∉ G)

end Audit.A4346s8
