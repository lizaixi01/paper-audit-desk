import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s83

open Classical in
noncomputable def homNum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : W → W → Prop) : ℕ :=
  Set.ncard {f : V → W | ∀ u v, G.Adj u v → H (f u) (f v)}

noncomputable def kbipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  SimpleGraph.fromRel (fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j)

open Classical in
noncomputable def claim_1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : W → W → Prop),
    (∀ x y, H x y → H y x) →
    G.CliqueFree 3 →
    (∀ v : V, 0 < G.degree v) →
    (homNum G H : ℝ) ≤
      ∏ e ∈ G.edgeFinset,
        (homNum (kbipartite (G.degree (Quot.out e).1) (G.degree (Quot.out e).2)) H : ℝ) ^
          ((1 : ℝ) / ((G.degree (Quot.out e).1 : ℝ) * (G.degree (Quot.out e).2 : ℝ)))

end Audit.A3761s83
