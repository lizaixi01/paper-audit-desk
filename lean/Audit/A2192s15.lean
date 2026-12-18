import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s15

open Matrix
open Classical

noncomputable def alphaMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => a * (if u = v then (G.degree u : ℝ) else 0) +
    (1-a) * G.adjMatrix ℝ u v

noncomputable def graphRadius {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' {z | ((alphaMatrix G a).charpoly.map (algebraMap ℝ ℂ)).IsRoot z})

noncomputable def printedBound (n : ℕ) (a : ℝ) : ℝ :=
  if a ≤ 1/2 then 2*a + 2*(1-a)*Real.cos (Real.pi/(n : ℝ))
  else 2*a + 2*a*Real.cos (Real.pi/(n : ℝ)) -
    2*(2*a-1)*Real.cos (Real.pi/((n : ℝ)+1))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ a : ℝ, 1 ≤ n → 0 ≤ a → a ≤ 1 →
    printedBound n a ≤ graphRadius (SimpleGraph.pathGraph n) a ∧
      (graphRadius (SimpleGraph.pathGraph n) a = printedBound n a ↔ a = 1/2)

end Audit.A2192s15
