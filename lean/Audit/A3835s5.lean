import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s5

open Classical in
noncomputable def mu (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (spectrum ℝ (G.adjMatrix ℝ))

open Classical in
def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree (r + 1) →
    ¬ Nonempty (SimpleGraph.Iso G (SimpleGraph.turanGraph n r)) →
    mu n G < mu n (SimpleGraph.turanGraph n r)

end Audit.A3835s5
