import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s6

structure PaperGraph where
  V : Type
  edge : V → V → Prop
  degree : V → ℕ
  maxDegree : ℕ
  simple : Prop
  undirected : Prop
  reduced : Prop
  hasShortEdge : Prop
  optimalVertex : V → Prop

def claim_1 : Prop :=
  ∀ (G : PaperGraph) (θ : ℕ),
    θ = 6 ∨ θ = 7 ∨ θ = 8 →
    G.maxDegree = θ →
    G.maxDegree ≤ θ →
    G.reduced →
    ¬ G.hasShortEdge →
    ∃ v : G.V, G.optimalVertex v

end Audit.A3513s6
