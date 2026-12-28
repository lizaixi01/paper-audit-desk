import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s8

def edgeChromaticIndexLe {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → V → Option (Fin k),
    (∀ u v : V, G.Adj u v → c u v = c v u) ∧
    (∀ u v : V, G.Adj u v → c u v ≠ none) ∧
    (∀ v u w : V, G.Adj v u → G.Adj v w → u ≠ w → c v u ≠ c v w)

def vertexDegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w : V => G.Adj v w)).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    (∀ v : V, vertexDegree G v ≤ D) →
      edgeChromaticIndexLe G (D + 1) ∧
        ((Finset.univ.filter (fun v : V => vertexDegree G v = D)).card ≤ 2 →
          edgeChromaticIndexLe G D)

end Audit.A3635s8
