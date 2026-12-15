import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s83

noncomputable def homCount {V W : Type*} (G : SimpleGraph V) (H : W → W → Prop) : ℕ :=
  Set.ncard {f : V → W | ∀ u v, G.Adj u v → H (f u) (f v)}

def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  SimpleGraph.fromRel fun u v => u.isLeft = true ∧ v.isRight = true

noncomputable def claim_1 : Prop :=
  ∀ (V W : Type*) [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : W → W → Prop),
    G.CliqueFree 3 →
    (homCount G H : ℝ) ≤
      ∏ e ∈ G.edgeFinset,
        (homCount
          (completeBipartite (G.degree (Quot.out e).1) (G.degree (Quot.out e).2)) H : ℝ) ^
          (1 / ((G.degree (Quot.out e).1 : ℝ) * (G.degree (Quot.out e).2 : ℝ)))

end Audit.A3761s83
