import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s48

def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V) (k l : ℕ) (hkl : k ≤ l)
    (n : ℕ) (hn : n = Fintype.card V)
    (μ Δ : ℝ) (x : V → ℝ),
    letI : DecidableEq V := Classical.decEq V
    letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
    let A : Matrix V V ℝ := fun u v => if G.Adj u v then 1 else 0
    let C : Matrix V V ℝ :=
      A * A - ((k : ℝ) + 1 - (l : ℝ)) • A
        - (((n : ℝ) - 1) * (l : ℝ)) • (1 : Matrix V V ℝ)
    let rowSum : V → ℝ := fun u => ∑ v, C u v
    let commonNeighbors : V → V → Finset V := fun u v =>
      Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)
    G.Connected →
    μ = ((k : ℝ) - (l : ℝ) + 1 +
      Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    μ < Δ →
    (∃ y : V → ℝ, y ≠ 0 ∧ A.mulVec y = μ • y) →
    (∀ r : ℝ, (∃ y : V → ℝ, y ≠ 0 ∧ A.mulVec y = r • y) → r ≤ μ) →
    x ≠ 0 →
    (∀ u, 0 < x u) →
    (∑ u, x u) = 1 →
    C.mulVec x = (μ ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * μ
      - (((n : ℝ) - 1) * (l : ℝ))) • x →
    (∀ u, rowSum u ≤ 0) →
    Δ ^ 2 - Δ * ((k : ℝ) - (l : ℝ) + 1) > (l : ℝ) * ((n : ℝ) - 1) ∧
      μ ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * μ - (((n : ℝ) - 1) * (l : ℝ)) = 0 ∧
      (∀ u, rowSum u = 0) ∧
      (∀ u v, G.Adj u v →
        (commonNeighbors u v).card = k ∧
        (∀ w, (w ∈ commonNeighbors u v) ↔ (G.Adj u w ∧ G.Adj v w))) ∧
      (∀ u v, ¬ G.Adj u v →
        (commonNeighbors u v).card = l ∧
        (∀ w, (w ∈ commonNeighbors u v) ↔ (G.Adj u w ∧ G.Adj v w)))

end Audit.A3835s48
