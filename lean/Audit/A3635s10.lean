import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s10

noncomputable def neighborCountIn {V : Type} (G : SimpleGraph V) (v : V) (T : Finset V) : ℕ :=
  letI : DecidablePred (fun w : V => G.Adj v w) :=
    fun w => Classical.propDecidable (G.Adj v w);
  (T.filter (fun w : V => G.Adj v w)).card

noncomputable def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  neighborCountIn G v Finset.univ

noncomputable def cutEdgeCount {V : Type} (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ s ∈ S, neighborCountIn G s T

def IsGFactor {V : Type} [Fintype V] (G H : SimpleGraph V) (f g : V → ℤ) : Prop :=
  (∀ x y : V, H.Adj x y → G.Adj x y) ∧
    ∀ w : V, g w ≤ (vertexDegree H w : ℤ) ∧ (vertexDegree H w : ℤ) ≤ f w

def CutCondition {V : Type} [Fintype V] (G : SimpleGraph V) (f g : V → ℤ) : Prop :=
  ∀ S T : Finset V,
    (∀ v : V, v ∈ S → v ∈ T → False) →
      (∑ s ∈ S, f s) + (∑ t ∈ T, ((vertexDegree G t : ℤ) - g t)) ≥
        (cutEdgeCount G S T : ℤ)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (f g : V → ℤ),
    (∀ x : V, 0 ≤ g x ∧ g x < f x ∧ f x ≤ (vertexDegree G x : ℤ)) →
      ((∃ H : SimpleGraph V, IsGFactor G H f g) ↔ CutCondition G f g)

end Audit.A3635s10
