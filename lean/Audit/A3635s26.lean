import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s26

noncomputable def setCard {V : Type} (S : Set V) : ℕ :=
  Nat.card {x : V // x ∈ S}

noncomputable def crossEdges {V : Type} (G : SimpleGraph V) (S T : Set V) : ℕ :=
  Nat.card {p : V × V // p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2}

def upperRegularEdgeSet {V : Type} [Fintype V] (G R : SimpleGraph V) (ρ ξ : ℝ) : Prop :=
  ∀ S T : Set V, Disjoint S T →
    ξ * (Fintype.card V : ℝ) ≤ (setCard S : ℝ) →
    ξ * (Fintype.card V : ℝ) ≤ (setCard T : ℝ) →
    (crossEdges R S T : ℝ) ≤
      ρ * (crossEdges G S T : ℝ) + ξ * (setCard S : ℝ) * (setCard T : ℝ)

def upperRegularGraph {V : Type} (G : SimpleGraph V) (W : Set V) (ρ η : ℝ) : Prop :=
  ∀ S T : Set V, S ⊆ W → T ⊆ W → Disjoint S T →
    η * (setCard W : ℝ) ≤ (setCard S : ℝ) →
    η * (setCard W : ℝ) ≤ (setCard T : ℝ) →
    (crossEdges G S T : ℝ) ≤ (ρ + η) * (setCard S : ℝ) * (setCard T : ℝ)

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (ρ ξ : ℝ),
    0 < ρ → ρ < 1 → 0 < ξ → ξ < 1 →
    ∀ (G H : SimpleGraph V) (W : Set V),
      (∀ x y : V, H.Adj x y → G.Adj x y) →
      (∀ x y : V, H.Adj x y → x ∈ W ∧ y ∈ W) →
      ξ * (Fintype.card V : ℝ) < (setCard W : ℝ) →
      upperRegularEdgeSet G H ρ ξ →
      upperRegularGraph H W ρ
        (ξ * (Fintype.card V : ℝ) / (setCard W : ℝ))

end Audit.A3635s26
