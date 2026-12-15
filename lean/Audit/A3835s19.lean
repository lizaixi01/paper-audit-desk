import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s19

open Classical in
noncomputable def graphMu {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

open Classical in
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    4 ≤ Fintype.card V →
    (Finset.univ.filter (fun v : V => G.degree v = Fintype.card V - 1)).card
      = Fintype.card V - 2 →
    (Finset.univ.filter (fun v : V => G.degree v = Fintype.card V - 2)).card = 2 →
    graphMu G
      - 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)
      > 1 / (2 * (G.edgeFinset.card : ℝ) + 2 * (Fintype.card V : ℝ))

end Audit.A3835s19
