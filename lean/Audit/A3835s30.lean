import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s30

noncomputable def spectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℝ := by
  classical
  exact sSup {x : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧
    ∀ i, (∑ j, if G.Adj i j then v j else 0) = x * v i}

def subregular {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Prop := by
  classical
  exact ∃ d : ℕ,
    (Finset.univ.filter (fun u => G.degree u = d)).card = 1 ∧
    (Finset.univ.filter (fun u => G.degree u = d + 1)).card = 1 ∧
    ∀ u : V, G.degree u = d ∨ G.degree u = d + 1

noncomputable def quotientMatrix (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j =>
    if i = 0 then
      if j = 0 then 0 else ((k : ℝ) - 1) / ((n : ℝ) - 1)
    else
      if j = 0 then (k : ℝ) - 1
      else (k : ℝ) - ((k : ℝ) - 1) / ((n : ℝ) - 1))

def claim_1 : Prop := by
  classical
  refine ∀ (V : Type*) [Fintype V] (G : SimpleGraph V)
    (n m k : ℕ) (Δ δ : ℕ), ?_
  let c : ℝ := ((n : ℝ) * k - 1) / n + 1 / ((n : ℝ) * (k + 3))
  let P : Polynomial ℝ := (quotientMatrix n k).charpoly
  exact
    Fintype.card V = n →
    4 ≤ n →
    (¬ ∀ u v : V, G.degree u = G.degree v) →
    subregular G →
    G.maxDegree = Δ →
    G.minDegree = δ →
    (Finset.univ.filter (fun u => G.degree u = δ)).card = 1 →
    Δ = k →
    2 * m = n * k - 1 →
    k ≤ n - 2 →
    c = (k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) * (k + 2)) ∧
    P.eval c =
      (((k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) * (k + 2))) *
        (((k : ℝ) - ((k : ℝ) + 1) / ((n : ℝ) * (k + 2))) -
          ((k : ℝ) - ((k : ℝ) - 1) / ((n : ℝ) - 1))) -
        (((k : ℝ) - 1) ^ 2) / ((n : ℝ) - 1)) ∧
    P.eval c =
      (-((k : ℝ) * ((k : ℝ) + 1)) / ((n : ℝ) * (k + 2)) +
        (1 / (n : ℝ) ^ 2) * (((k : ℝ) + 1) / (k + 2)) ^ 2 +
        ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) * (k + 2)) +
        ((k : ℝ) - 1) / n) ∧
    P.eval c =
      (-2 / ((n : ℝ) * (k + 2)) +
        (1 / (n : ℝ) ^ 2) * (((k : ℝ) + 1) / (k + 2)) ^ 2 +
        ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) * (k + 2))) ∧
    P.eval c =
      (1 / ((n : ℝ) ^ 2 * (k + 2))) *
        (-2 * n + 2 * k + 1 + 1 / ((k : ℝ) + 2) +
          ((k : ℝ) - 1) / ((n : ℝ) - 1)) ∧
    P.eval c <
      (1 / ((n : ℝ) ^ 2 * (k + 2))) *
        (-2 * n + 2 * (n - 2) + 1 + 1 / (1 + 2) + 1) ∧
    P.eval c < 0 ∧
    0 ≤ P.eval (spectralRadius G) ∧
    spectralRadius G > c

end Audit.A3835s30
