import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s3

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) (S : Finset V) (k d : ℕ),
    0 ≤ α → α ≤ 1 → S.card = k →
    (∀ v ∈ S, G.degree v = d) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w : V,
      (G.Adj v w ∧ w ≠ u) ↔ (G.Adj u w ∧ w ≠ v)) →
    let A : Matrix V V ℝ := fun i j =>
      if i = j then α * (G.degree i : ℝ) else if G.Adj i j then 1 - α else 0
    ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      Polynomial.rootMultiplicity (((d + 1 : ℕ) : ℝ) * α - 1) (Matrix.charpoly A) ≥ k - 1) ∧
    ((∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) →
      Polynomial.rootMultiplicity ((d : ℕ) * α) (Matrix.charpoly A) ≥ k - 1)

end Audit.A8889s3
