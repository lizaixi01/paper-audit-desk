import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s3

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

/-- `H` has maximum degree at least 2. -/
def HasMaxDegAtLeastTwo {v : ℕ} (H : SimpleGraph (Fin v)) : Prop :=
  ∃ u : Fin v, 2 ≤ (Finset.univ.filter (fun w : Fin v => H.Adj u w)).card

/-- `G` contains a subgraph isomorphic to `H`. -/
def ContainsCopy {v n : ℕ} (H : SimpleGraph (Fin v)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin v ↪ Fin n, ∀ x y : Fin v, H.Adj x y → G.Adj (f x) (f y)

/-- Extremal number `ex(G, H)`: maximum number of edges in an `H`-free subgraph of `G`. -/
noncomputable def exSubgraph {v n : ℕ} (H : SimpleGraph (Fin v)) (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun J : SimpleGraph (Fin n) => J ≤ G ∧ ¬ ContainsCopy H J)).sup
    (fun J => J.edgeFinset.card)

/-- Probability that the Erdős-Rényi random graph `G(n, p)` satisfies property `P`. -/
noncomputable def probGnp (n : ℕ) (p : ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n),
    if P G then p ^ G.edgeFinset.card * (1 - p) ^ (Nat.choose n 2 - G.edgeFinset.card) else 0

/-- Section 1.2 of arXiv:1204.6530v2:
For every graph H with maximum degree at least 2 and every δ in (0, 1/(χ(H)-1)),
there exists c > 0 such that if p_n ≤ c * n^(-1/m₂(H)) eventually, then a.a.s.
ex(G(n, p_n), H) > (1 - 1/(χ(H) - 1) + δ) * choose(n, 2) * p_n. -/
def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), HasMaxDegAtLeastTwo H →
    ∀ δ : ℝ, 0 < δ → δ < 1 / ((chi H : ℝ) - 1) →
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          (∀ᶠ n : ℕ in Filter.atTop, p n ≤ c * (n : ℝ) ^ (-(1 / m2 H))) →
          Filter.Tendsto
            (fun n : ℕ => probGnp n (p n) (fun G =>
              (1 - 1 / ((chi H : ℝ) - 1) + δ) * (Nat.choose n 2 : ℝ) * p n <
                (exSubgraph H G : ℝ)))
            Filter.atTop (nhds 1)

end Audit.A4253s3
