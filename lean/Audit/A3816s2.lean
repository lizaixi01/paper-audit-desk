import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s2

/-- Edge-type quadratic equations for a pair of vertices. -/
def edgeEq (a b : Fin 4 → ℝ) (i j : Fin 4) : Prop :=
  (a i ^ 2 - b i ^ 2 + a i * a j - b i * b j + a j ^ 2 - b j ^ 2 = 0) ∧
    (2 * a i * b i + a i * b j + a j * b i + 2 * a j * b j = 0)

/-- The square system of n = 35 quadratic equations in 35 real unknowns
    a_i, b_i, c_i, d_i (i = 1,…,4), u, w_i (i = 1,…,18). -/
def colorEqs (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ) : Prop :=
  (∀ i : Fin 4,
      (a i * c i - b i * d i - u ^ 2 = 0) ∧
      (b i * c i + a i * d i = 0) ∧
      (c i * u - a i ^ 2 + b i ^ 2 = 0) ∧
      (d i * u - 2 * a i * b i = 0) ∧
      (a i * u - c i ^ 2 + d i ^ 2 = 0) ∧
      (b i * u - 2 * d i * c i = 0)) ∧
  (edgeEq a b 0 2 ∧ edgeEq a b 0 3 ∧ edgeEq a b 0 1 ∧
    edgeEq a b 1 2 ∧ edgeEq a b 2 3) ∧
  (∑ i : Fin 18, w i ^ 2 = 0)

/-- The system has a nonzero real solution. -/
def hasNonzeroSol : Prop :=
  ∃ (a b c d : Fin 4 → ℝ) (u : ℝ) (w : Fin 18 → ℝ),
    colorEqs a b c d u w ∧
      ¬ (u = 0 ∧ (∀ i, a i = 0) ∧ (∀ i, b i = 0) ∧ (∀ i, c i = 0) ∧
          (∀ i, d i = 0) ∧ (∀ i, w i = 0))

/-- Proper 3-coloring of the graph on vertices {1,2,3,4}
    with edges {1,2},{1,3},{1,4},{2,3},{3,4}. -/
def is3Colorable : Prop :=
  ∃ κ : Fin 4 → Fin 3,
    κ 0 ≠ κ 1 ∧ κ 0 ≠ κ 2 ∧ κ 0 ≠ κ 3 ∧ κ 1 ≠ κ 2 ∧ κ 2 ≠ κ 3

def claim_1 : Prop := hasNonzeroSol ↔ is3Colorable

end Audit.A3816s2
