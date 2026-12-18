import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s2

open Matrix
open Classical

noncomputable def alphaMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => a * (if u = v then (G.degree u : ℝ) else 0) +
    (1-a) * G.adjMatrix ℝ u v

noncomputable def graphRadius {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' {z | ((alphaMatrix G a).charpoly.map (algebraMap ℝ ℂ)).IsRoot z})

def star (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u.val = 0 ∧ v.val ≠ 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (a : ℝ), T.IsTree → 0 ≤ a → a ≤ 1 →
    let B := (a*(n : ℝ) + Real.sqrt (a^2*(n : ℝ)^2 + 4*((n : ℝ)-1)*(1-2*a)))/2
    graphRadius T a ≤ B ∧ (graphRadius T a = B ↔ Nonempty (T ≃g star n))

end Audit.A2192s2
