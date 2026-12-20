import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8875s1

structure GraphAtVertex where
  Vertex : Type
  vertex_nonempty : Nonempty Vertex
  averageEccentricityAfterAttach : ℕ → ℕ → ℝ

def claim_1 : Prop :=
  ∀ (G : GraphAtVertex) (p q : ℕ), p ≥ q → q ≥ 1 →
    G.averageEccentricityAfterAttach p q <
      G.averageEccentricityAfterAttach (p + 1) (q - 1)

end Audit.A8875s1
