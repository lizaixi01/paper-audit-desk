import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s2

noncomputable def colorRoot (k : Fin 3) : ℂ :=
  (-(1 / 2 : ℝ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) ^ (k : ℕ)

def leftEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)}

def rightEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (1, 3)}

def properThreeColoring (E : Finset (Fin 4 × Fin 4)) (f : Fin 4 → Fin 3) : Prop :=
  ∀ p ∈ E, f p.1 ≠ f p.2

def vertexValue (a b : Fin 4 → ℝ) (i : Fin 4) : ℂ := (a i : ℂ) + Complex.I * (b i : ℂ)

def colorsViaRoots (a b : Fin 4 → ℝ) (f : Fin 4 → Fin 3) : Prop :=
  ∀ i : Fin 4, vertexValue a b i = colorRoot (f i)

def graphEqs (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ) : Prop :=
  a 0 * c 0 - b 0 * d 0 - u ^ 2 = 0 ∧
  b 0 * c 0 + a 0 * d 0 = 0 ∧
  c 0 * u - a 0 ^ 2 + b 0 ^ 2 = 0 ∧
  d 0 * u - 2 * a 0 * b 0 = 0 ∧
  a 0 * u - c 0 ^ 2 + d 0 ^ 2 = 0 ∧
  b 0 * u - 2 * d 0 * c 0 = 0 ∧
  a 1 * c 1 - b 1 * d 1 - u ^ 2 = 0 ∧
  b 1 * c 1 + a 1 * d 1 = 0 ∧
  c 1 * u - a 1 ^ 2 + b 1 ^ 2 = 0 ∧
  d 1 * u - 2 * a 1 * b 1 = 0 ∧
  a 1 * u - c 1 ^ 2 + d 1 ^ 2 = 0 ∧
  b 1 * u - 2 * d 1 * c 1 = 0 ∧
  a 2 * c 2 - b 2 * d 2 - u ^ 2 = 0 ∧
  b 2 * c 2 + a 2 * d 2 = 0 ∧
  c 2 * u - a 2 ^ 2 + b 2 ^ 2 = 0 ∧
  d 2 * u - 2 * a 2 * b 2 = 0 ∧
  a 2 * u - c 2 ^ 2 + d 2 ^ 2 = 0 ∧
  b 2 * u - 2 * d 2 * c 2 = 0 ∧
  a 3 * c 3 - b 3 * d 3 - u ^ 2 = 0 ∧
  b 3 * c 3 + a 3 * d 3 = 0 ∧
  c 3 * u - a 3 ^ 2 + b 3 ^ 2 = 0 ∧
  d 3 * u - 2 * a 3 * b 3 = 0 ∧
  a 3 * u - c 3 ^ 2 + d 3 ^ 2 = 0 ∧
  b 3 * u - 2 * d 3 * c 3 = 0 ∧
  a 0 ^ 2 - b 0 ^ 2 + a 0 * a 2 - b 0 * b 2 + a 2 ^ 2 - b 2 ^ 2 = 0 ∧
  a 0 ^ 2 - b 0 ^ 2 + a 0 * a 3 - b 0 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  a 0 ^ 2 - b 0 ^ 2 + a 0 * a 1 - b 0 * b 1 + a 1 ^ 2 - b 1 ^ 2 = 0 ∧
  a 1 ^ 2 - b 1 ^ 2 + a 1 * a 2 - b 1 * b 2 + a 2 ^ 2 - b 2 ^ 2 = 0 ∧
  a 2 ^ 2 - b 2 ^ 2 + a 2 * a 3 - b 2 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  2 * a 0 * b 0 + a 0 * b 1 + a 1 * b 0 + 2 * a 1 * b 1 = 0 ∧
  2 * a 1 * b 1 + a 1 * b 2 + a 2 * b 1 + 2 * a 2 * b 2 = 0 ∧
  2 * a 0 * b 0 + a 0 * b 2 + a 1 * b 0 + 2 * a 2 * b 2 = 0 ∧
  2 * a 0 * b 0 + a 0 * b 3 + a 3 * b 0 + 2 * a 3 * b 3 = 0 ∧
  2 * a 2 * b 2 + a 2 * b 3 + a 3 * b 2 + 2 * a 3 * b 3 = 0 ∧
  (∑ i : Fin 18, w i ^ 2) = 0

def extraEdgeEqs (a b : Fin 4 → ℝ) : Prop :=
  a 1 ^ 2 - b 1 ^ 2 + a 1 * a 3 - b 1 * b 3 + a 3 ^ 2 - b 3 ^ 2 = 0 ∧
  2 * a 1 * b 1 + a 1 * b 3 + a 3 * b 1 + 2 * a 3 * b 3 = 0

def claim_1 : Prop :=
  (∀ f : Fin 4 → Fin 3, properThreeColoring leftEdges f ↔
    ∃ a b c d : Fin 4 → ℝ, ∃ w : Fin 18 → ℝ,
      graphEqs a b c d 1 w ∧ (∀ i : Fin 18, w i = 0) ∧ colorsViaRoots a b f) ∧
  (∀ a b c d : Fin 4 → ℝ, ∀ u : ℝ, ∀ w : Fin 18 → ℝ,
    graphEqs a b c d u w → extraEdgeEqs a b →
    (∀ i : Fin 4, a i = 0 ∧ b i = 0 ∧ c i = 0 ∧ d i = 0) ∧ u = 0 ∧ (∀ i : Fin 18, w i = 0))

end Audit.A3816s2
