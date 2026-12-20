import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7033s2

open scoped BigOperators

def hasRainbowTripleTrees (n l : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ color : Sym2 (Fin n) → Fin l,
    ∀ S : Finset (Fin n), S.card = 3 →
      ∃ T : G.Subgraph, (S : Set (Fin n)) ⊆ T.verts ∧
        T.coe.IsTree ∧ Set.InjOn color T.edgeSet

def rainbowSizeAtMost (n l B : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
    G.Connected ∧ G.edgeFinset.card ≤ B ∧ hasRainbowTripleTrees n l G

def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → rainbowSizeAtMost n 4 (n.choose 2 - n + 1)

end Audit.A7033s2
