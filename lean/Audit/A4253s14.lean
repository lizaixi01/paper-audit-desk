import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s14

open scoped Classical

/-- Number of edges of `H` induced on a vertex subset `S`. -/
noncomputable def inducedEdgeCount {v : ℕ} (H : SimpleGraph (Fin v)) (S : Finset (Fin v)) : ℕ :=
  (H.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)).card

/-- The 2-density `m_2(H)` of a finite simple graph `H`. -/
noncomputable def m2 {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup (((Finset.univ.filter (fun S : Finset (Fin v) => 3 ≤ S.card)).image
    (fun S => ((inducedEdgeCount H S : ℝ) - 1) / ((S.card : ℝ) - 2))) : Set ℝ)

/-- Ramsey arrow property: every `r`-colouring of the edges of `G` yields a monochromatic copy of `H`. -/
def RamseyArrow {v n : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin v)) (r : ℕ) : Prop :=
  ∀ col : Sym2 (Fin n) → Fin r,
    ∃ (c : Fin r) (f : Fin v ↪ Fin n),
      ∀ x y : Fin v, H.Adj x y → G.Adj (f x) (f y) ∧ col s(f x, f y) = c

/-- Probability that the Erdős-Rényi random graph `G(n, p)` satisfies property `P`. -/
noncomputable def probGnp (n : ℕ) (p : ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∑ G : SimpleGraph (Fin n),
    if P G then p ^ G.edgeFinset.card * (1 - p) ^ (Nat.choose n 2 - G.edgeFinset.card) else 0

/-- Theorem 1.10 of arXiv:1204.6530v2:
For every graph H that is not a forest and every positive integer r, there exist constants
c > 0 and C > 0 such that for any probability sequence p_n in [0, 1],
Pr(G(n, p_n) -> (H)_r) tends to 1 if p_n ≥ C * n^(-1/m₂(H)) eventually,
and tends to 0 if p_n ≤ c * n^(-1/m₂(H)) eventually. -/
def claim_1 : Prop :=
  ∀ (v : ℕ) (H : SimpleGraph (Fin v)), ¬ H.IsAcyclic →
    ∀ r : ℕ, 1 ≤ r →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          ((∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-(1 / m2 H)) ≤ p n) →
            Filter.Tendsto (fun n : ℕ => probGnp n (p n) (fun G => RamseyArrow G H r))
              Filter.atTop (nhds 1)) ∧
          ((∀ᶠ n : ℕ in Filter.atTop, p n ≤ c * (n : ℝ) ^ (-(1 / m2 H))) →
            Filter.Tendsto (fun n : ℕ => probGnp n (p n) (fun G => RamseyArrow G H r))
              Filter.atTop (nhds 0))

end Audit.A4253s14
