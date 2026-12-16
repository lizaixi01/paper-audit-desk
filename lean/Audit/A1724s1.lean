import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1724s1

def CompleteMultipartiteGraph {n t : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin t) : Prop :=
  Function.Surjective f ∧ ∀ u v, G.Adj u v ↔ f u ≠ f v

def claim_1 : Prop :=
  ∀ (n t : ℕ) (G : SimpleGraph (Fin n)) (f : Fin n → Fin t),
    CompleteMultipartiteGraph G f → t = 2 →
    ∃ c : Fin n → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v

end Audit.A1724s1
