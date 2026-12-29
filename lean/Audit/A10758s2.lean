import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10758s2

-- arXiv:1805.04021v3, Section 4, sentence immediately following (15).
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Set V) (w : V),
    Disjoint A B →
    A ∪ B = Set.univ →
    (∀ x y : V, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) →
    G.Connected →
    w ∈ A →
    2 ≤ G.degree w →
    (∀ x : V, G.degree x ≤ G.degree w) →
    ∀ v ∈ G.neighborFinset w,
      let Δ : ℝ := G.degree w
      let d : ℝ := G.degree v
      let incoming := (G.neighborFinset v).filter (fun u => G.dist w u = 2)
      1 / (Δ * d) = ∑ _u ∈ incoming, 1 / (Δ * d * (d - 1))

end Audit.A10758s2
