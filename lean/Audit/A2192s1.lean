import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s1

open Matrix
open Classical

noncomputable def alphaMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => a * (if u = v then (G.degree u : ℝ) else 0) +
    (1-a) * G.adjMatrix ℝ u v

noncomputable def graphRadius {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' {z | ((alphaMatrix G a).charpoly.map (algebraMap ℝ ℂ)).IsRoot z})

noncomputable def bound (Δ : ℕ) (a : ℝ) : ℝ :=
  a*(Δ : ℝ) + 2*(1-a)*Real.sqrt ((Δ : ℝ)-1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ (n : ℕ) (T : SimpleGraph (Fin n)) (a : ℝ), T.IsTree → 1 ≤ T.maxDegree →
    0 ≤ a → a ≤ 1 → graphRadius T a < bound T.maxDegree a) ∧
  (∀ (Δ : ℕ) (a : ℝ), 1 ≤ Δ → 0 ≤ a → a ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = Δ ∧
      bound Δ a - ε < graphRadius T a)

end Audit.A2192s1
