import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s21

open scoped BigOperators

def adjacencyEntry {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v w : V) : ℝ :=
  if G.Adj v w then 1 else 0

def graphEigenvalue {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) : Prop :=
  ∃ f : V → ℝ, f ≠ 0 ∧
    ∀ v, (∑ w, adjacencyEntry G v w * f w) = x * f v

noncomputable def adjacencySpectralRadius {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {x : ℝ | graphEigenvalue G x}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    4 ≤ Fintype.card V →
    (Finset.univ.filter (fun v : V => G.degree v = Fintype.card V - 2)).card =
      Fintype.card V - 2 →
    (Finset.univ.filter (fun v : V => G.degree v = Fintype.card V - 1)).card = 2 →
    let n : ℝ := Fintype.card V
    let m : ℝ := G.edgeFinset.card
    let μ : ℝ := adjacencySpectralRadius G
    2 * m = n ^ 2 - 2 * n + 2 →
    μ - 2 * m / n =
      (Real.sqrt (n ^ 2 - 2 * n + 9) - (n - 1 + 4 / n)) / 2 ∧
    (Real.sqrt (n ^ 2 - 2 * n + 9) - (n - 1 + 4 / n)) / 2 =
      (4 * n - 8) / (n ^ 2 *
        (Real.sqrt (n ^ 2 - 2 * n + 9) + (n - 1 + 4 / n))) ∧
    (4 * n - 8) / (n ^ 2 *
      (Real.sqrt (n ^ 2 - 2 * n + 9) + (n - 1 + 4 / n))) >
      (4 * n - 8) / (n ^ 2 * (n + 1 + (n - 1 + 4 / n))) ∧
    (4 * n - 8) / (n ^ 2 * (n + 1 + (n - 1 + 4 / n))) =
      (2 * n - 4) / (n * (n ^ 2 + 2)) ∧
    (2 * n - 4) / (n * (n ^ 2 + 2)) ≥ 1 / (n ^ 2 + 2) ∧
    1 / (n ^ 2 + 2) = 1 / (2 * m + 2 * n)

end Audit.A3835s21
