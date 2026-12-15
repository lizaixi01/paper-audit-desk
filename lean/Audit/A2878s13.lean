import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2878s13

noncomputable def ed {V : Type} (G H : SimpleGraph V) : ℕ :=
  ((G.edgeSet \ H.edgeSet) ∪ (H.edgeSet \ G.edgeSet)).ncard

noncomputable def ecount {V : Type} (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (α : ℝ) (n : ℕ)
    (G H K : SimpleGraph V),
    0 < α →
    Fintype.card V = n →
    H ≤ G →
    (ecount G : ℝ) - α * (n : ℝ) ^ 2 < (ecount H : ℝ) →
    (ed K H : ℝ) < 6 * α * (n : ℝ) ^ 2 →
    ed K G ≤ ed K H + ed H G ∧
    ed H G = ecount G - ecount H ∧
    (ed K G : ℝ) ≤ 7 * α * (n : ℝ) ^ 2

end Audit.A2878s13
