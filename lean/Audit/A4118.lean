import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4118

open Function Set

/-- Lemma (P. Hall's marriage theorem, th:hall): Fix a bipartite graph G on vertex
    sets L and R (with |L| <= |R|). There exists a matching that entirely covers L
    iff for every subset S subseteq L, |S| <= |N_G(S)|, where N_G(S) denotes the
    set of neighbors of vertices in S. -/
def claim_1 : Prop :=
  ∀ (L R : Type) [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R],
    Fintype.card L ≤ Fintype.card R →
    ∀ (r : L → R → Prop) [DecidableRel r],
      (∃ f : L → R, Function.Injective f ∧ ∀ l : L, r l (f l)) ↔
      (∀ S : Finset L, S.card ≤ (Finset.univ.filter (fun b : R => ∃ l ∈ S, r l b)).card)

end Audit.A4118
