import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s52

def claim_1 : Prop :=
  let cl : Set ℕ → Set (Ultrafilter ℕ) := fun A => {p : Ultrafilter ℕ | A ∈ p}
  let principal : ℕ → Ultrafilter ℕ := fun n => pure n
  (∀ A B : Set ℕ, cl A ∩ cl B = cl (A ∩ B)) ∧
  ∃ τ : TopologicalSpace (Ultrafilter ℕ),
    letI : TopologicalSpace (Ultrafilter ℕ) := τ;
    TopologicalSpace.IsTopologicalBasis (Set.range cl) ∧
    CompactSpace (Ultrafilter ℕ) ∧
    T2Space (Ultrafilter ℕ) ∧
    Topology.IsEmbedding principal ∧
    DenseRange principal ∧
    ∀ A : Set ℕ, cl A = closure (principal '' A)

end Audit.A3307s52
