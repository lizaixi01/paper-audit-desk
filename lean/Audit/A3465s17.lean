import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s17

noncomputable def edgePairCount {α : Type*} [DecidableEq α] (R : SimpleGraph α) (X Y : Finset α) : ℕ :=
  @Finset.card (α × α)
    (@Finset.filter (α × α) (fun p => R.Adj p.1 p.2) (fun p => Classical.propDecidable _)
      (X ×ˢ Y))

noncomputable def edgeDensity {α : Type*} [DecidableEq α] (R : SimpleGraph α) (X Y : Finset α) : ℝ :=
  if X.card = 0 ∨ Y.card = 0 then 0
  else (edgePairCount R X Y : ℝ) / ((X.card : ℝ) * (Y.card : ℝ))

def epsilonRegularPair {α : Type*} [DecidableEq α] (R : SimpleGraph α) (ε : ℝ) (U W : Finset α) : Prop :=
  U.Nonempty ∧ W.Nonempty ∧
    ∀ X ⊆ U, ∀ Y ⊆ W,
      ε * (U.card : ℝ) ≤ (X.card : ℝ) →
      ε * (W.card : ℝ) ≤ (Y.card : ℝ) →
      |edgeDensity R X Y - edgeDensity R U W| ≤ ε

def goodOrderedPair {α : Type*} [DecidableEq α] (R : SimpleGraph α) (ε : ℝ)
    (Vi Vj Wi : Finset α) : Prop :=
  epsilonRegularPair R ε Vi Vj ∧
  epsilonRegularPair R ε Wi Vj ∧
  |edgeDensity R Wi Vj - edgeDensity R Vi Vj| ≤ ε

def reducedAdj {α : Type*} [DecidableEq α] {m : ℕ} (R : SimpleGraph α) (ε : ℝ)
    (V W : Fin m → Finset α) (i j : Fin m) : Prop :=
  i ≠ j ∧
    goodOrderedPair R ε (V i) (V j) (W i) ∧
    goodOrderedPair R ε (V j) (V i) (W j)

noncomputable def reducedEdgeCount {α : Type*} [DecidableEq α] {m : ℕ} (R : SimpleGraph α) (ε : ℝ)
    (V W : Fin m → Finset α) : ℕ :=
  @Finset.card (Fin m × Fin m)
    (@Finset.filter (Fin m × Fin m)
      (fun p => p.1 < p.2 ∧ reducedAdj R ε V W p.1 p.2)
      (fun p => Classical.propDecidable _)
      Finset.univ)

noncomputable def badPairCount {α : Type*} [DecidableEq α] {m : ℕ} (R : SimpleGraph α) (ε : ℝ)
    (V W : Fin m → Finset α) : ℕ :=
  @Finset.card (Fin m × Fin m)
    (@Finset.filter (Fin m × Fin m)
      (fun p => p.1 ≠ p.2 ∧ ¬ goodOrderedPair R ε (V p.1) (V p.2) (W p.1))
      (fun p => Classical.propDecidable _)
      Finset.univ)

def claim_1 : Prop :=
  ∀ (k n m m₀ M : ℕ) (ξ β ε δ η : ℝ) (α : Type*) [DecidableEq α] [Fintype α]
    (R : SimpleGraph α) (V W : Fin m → Finset α),
    3 ≤ k →
    0 < ξ →
    ξ < 1 / 10 →
    0 < δ →
    δ < (10 : ℝ) ^ (-15 : ℤ) →
    δ < ξ ^ 2 / (600 * (k + 2 : ℝ) ^ 2) →
    0 < η →
    β = ξ / (20 * (k + 2 : ℝ) ^ 2) →
    0 < ε →
    ε < η →
    ε < β ^ 2 →
    m₀ = ⌈1 / ε⌉₊ →
    m₀ ≤ m →
    m ≤ M →
    Fintype.card α = ⌊((k + 2 : ℝ) * (1 + ξ) * (n : ℝ))⌋₊ →
    0 < m →
    (∀ i : Fin m, (V i).Nonempty) →
    Finset.univ.biUnion V = Finset.univ →
    (∀ i j : Fin m, i ≠ j → Disjoint (V i) (V j)) →
    (∀ i j : Fin m, |((V i).card : ℤ) - ((V j).card : ℤ)| ≤ 1) →
    (∀ i : Fin m, W i ⊆ V i) →
    (∀ i : Fin m, epsilonRegularPair R ε (W i) (W i)) →
    (badPairCount R ε V W : ℝ) ≤ ε * (m : ℝ) ^ 2 →
    (1 - ε) * (m : ℝ) ^ 2 ≤ (reducedEdgeCount R ε V W : ℝ)

end Audit.A3465s17
