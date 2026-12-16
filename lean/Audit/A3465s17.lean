import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s17

open Finset SimpleGraph

noncomputable def edgeCount {α : Type*} (G : SimpleGraph α) (X Y : Finset α) : ℕ :=
  Nat.card {p : α × α // p.1 ∈ X ∧ p.2 ∈ Y ∧ G.Adj p.1 p.2}

noncomputable def edgeDensity {α : Type*} (G : SimpleGraph α) (X Y : Finset α) : ℝ :=
  (edgeCount G X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

noncomputable def epsRegularPair {α : Type*} (G : SimpleGraph α) (ε : ℝ) (U W : Finset α) : Prop :=
  U.Nonempty ∧ W.Nonempty ∧ ∀ X ⊆ U, ∀ Y ⊆ W, ε * (U.card : ℝ) ≤ (X.card : ℝ) → ε * (W.card : ℝ) ≤ (Y.card : ℝ) → |edgeDensity G X Y - edgeDensity G U W| ≤ ε

noncomputable def goodOrderedPair {α : Type*} (R : SimpleGraph α) (ε : ℝ) (Vi Vj Wi : Finset α) : Prop :=
  epsRegularPair R ε Vi Vj ∧ epsRegularPair R ε Wi Vj ∧ |edgeDensity R Wi Vj - edgeDensity R Vi Vj| ≤ ε

noncomputable def reducedAdj {α : Type*} {m : ℕ} (R : SimpleGraph α) (ε : ℝ) (V W : Fin m → Finset α) (i j : Fin m) : Prop :=
  i ≠ j ∧ goodOrderedPair R ε (V i) (V j) (W i)

noncomputable def reducedEdgeCount {α : Type*} {m : ℕ} (R : SimpleGraph α) (ε : ℝ) (V W : Fin m → Finset α) : ℕ :=
  Nat.card {p : Fin m × Fin m // reducedAdj R ε V W p.1 p.2}

noncomputable def badPairCount {α : Type*} {m : ℕ} (R : SimpleGraph α) (ε : ℝ) (V W : Fin m → Finset α) : ℕ :=
  Nat.card {p : Fin m × Fin m // p.1 ≠ p.2 ∧ ¬ goodOrderedPair R ε (V p.1) (V p.2) (W p.1)}

def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (R : SimpleGraph α) (m m₀ M : ℕ) (ε : ℝ),
    0 < ε → ε < 1 →
    m₀ ≤ m → m ≤ M → m₀ ≤ Fintype.card α →
    ∃ V : Fin m → Finset α, ∃ W : Fin m → Finset α,
      (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧
      Finset.univ.biUnion V = Finset.univ ∧
      (∀ i j, ((V i).card : ℝ) - ((V j).card : ℝ) ≤ 1 ∧ ((V j).card : ℝ) - ((V i).card : ℝ) ≤ 1) ∧
      (∀ i, W i ⊆ V i) ∧
      (∀ i, epsRegularPair R ε (W i) (W i)) ∧
      (badPairCount R ε V W : ℝ) ≤ ε * (m : ℝ) ^ 2 ∧
      (1 - ε) * (m : ℝ) ^ 2 ≤ (reducedEdgeCount R ε V W : ℝ)

end Audit.A3465s17
