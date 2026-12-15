import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s25

universe u

def subregular {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ v : V, ∀ a b : V, a ≠ v → b ≠ v → G.degree a = G.degree b

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type u) [Fintype V] [DecidableEq V],
    Fintype.card V = n →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      subregular G →
      ((∃ v : V, G.degree v = G.maxDegree ∧
          ∀ a : V, a ≠ v → G.degree a ≠ G.maxDegree) ∨
       ∃ v : V, G.degree v = G.minDegree ∧
          ∀ a : V, a ≠ v → G.degree a ≠ G.minDegree) ∧
      1 ≤ G.minDegree ∧ n < 2 * G.edgeFinset.card

end Audit.A3835s25
