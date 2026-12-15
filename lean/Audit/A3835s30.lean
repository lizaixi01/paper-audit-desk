import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s30

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

noncomputable def mu {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | (G.adjMatrix ℝ).charpoly.IsRoot x}

def claim_1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    (∀ v : Fin n, deg G v = k ∨ deg G v = k - 1) →
    (∃! v : Fin n, deg G v = k - 1) →
    2 * G.edgeFinset.card = n * k - 1 →
    mu G > ((n : ℝ) * (k : ℝ) - 1) / (n : ℝ) + 1 / ((n : ℝ) * ((k : ℝ) + 3))

end Audit.A3835s30
