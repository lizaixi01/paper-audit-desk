import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s12

open scoped Classical

noncomputable def indepFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.powerset.filter (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)

noncomputable def indepPoly {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ indepFinsets G, lam ^ I.card

noncomputable def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun x y => Sum.isLeft x ∧ Sum.isRight y)

noncomputable def claim_1 : Prop :=
  ∀ (N d : ℕ) (V : Type*) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = N → G.IsRegularOfDegree d → 0 < d →
    ∀ lam : ℝ, 0 ≤ lam →
      indepPoly G lam
        ≤ indepPoly (Kdd d) lam ^ ((N : ℝ) / (2 * d)) ∧
      indepPoly (Kdd d) lam ^ ((N : ℝ) / (2 * d))
        = (2 * (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * d))

end Audit.A3613s12
