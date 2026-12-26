import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3350s1

open scoped Classical

universe u

noncomputable def randicIndex {V : Type u} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    1 / Real.sqrt ((G.degree e.out.1 : ℝ) * (G.degree e.out.2 : ℝ))

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type u) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = n →
    (∀ v : V, ∃ w : V, G.Adj v w) →
    randicIndex G = (n : ℝ) / 2 -
      ∑ e ∈ G.edgeFinset,
        (1 / 2 : ℝ) * (1 / Real.sqrt (G.degree e.out.1 : ℝ) -
          1 / Real.sqrt (G.degree e.out.2 : ℝ)) ^ 2

end Audit.A3350s1
