import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s10

open scoped Classical

/-- Chromatic number of a finite simple graph on `Fin v`. -/
noncomputable def chi {v : ℕ} (H : SimpleGraph (Fin v)) : ℕ :=
  sInf {k : ℕ | ∃ col : Fin v → Fin k, ∀ x y : Fin v, H.Adj x y → col x ≠ col y}

/-- Number of edges of `H` induced on a vertex subset `S`. -/
noncomputable def inducedEdgeCount {v : ℕ} (H : SimpleGraph (Fin v)) (S : Finset (Fin v)) : ℕ :=
  (H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)).card

/-- The 2-density `m_2(H)` of a finite simple graph `H`. -/
noncomputable def m2 {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup (((Finset.univ.filter (fun S : Finset (Fin v) => 3 ≤ S.card)).image
    (fun S => ((inducedEdgeCount H S : ℝ) - 1) / ((S.card : ℝ) - 2))) : Set ℝ)

/-- `G` contains a subgraph isomorphic to `H`. -/
def ContainsCopy {v n : ℕ} (H : SimpleGraph (Fin v)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin v ↪ Fin n, ∀ x y : Fin v, H.Adj x y → G.Adj (f x) (f y)

/-- Probability that a uniformly random `n`-vertex graph with `m` edges is `H`-free. -/
noncomputable def probGnmHFree {v : ℕ} (H : SimpleGraph (Fin v)) (n m : ℕ) : ℝ :=
  ((Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      G.edgeFinset.card = m ∧ ¬ ContainsCopy H G)).card : ℝ) /
    ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => G.edgeFinset.card = m)).card : ℝ)

/-- Corollary 1.8 of arXiv:1204.6530v2:
For every graph H with χ(H) ≥ 3 and every ε > 0, there exist C > 0 and n₀ such that
for all n ≥ n₀ and m with C * n^(2 - 1/m₂(H)) ≤ m ≤ n²/C,
((χ(H) - 2)/(χ(H) - 1) - ε)^m ≤ Pr(G_{n,m} is H-free) ≤ ((χ(H) - 2)/(χ(H) - 1) + ε)^m. -/
def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), 3 ≤ chi H →
    ∀ ε : ℝ, 0 < ε →
      ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧
        ∀ n : ℕ, n₀ ≤ n →
          ∀ m : ℕ, C * (n : ℝ) ^ (2 - 1 / m2 H) ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) ^ 2 / C →
            (((chi H : ℝ) - 2) / ((chi H : ℝ) - 1) - ε) ^ m ≤ probGnmHFree H n m ∧
            probGnmHFree H n m ≤ (((chi H : ℝ) - 2) / ((chi H : ℝ) - 1) + ε) ^ m

end Audit.A4253s10
