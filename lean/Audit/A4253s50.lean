import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s50

open scoped Classical

/-- Chromatic number χ(H) of a finite simple graph H on Fin h. -/
noncomputable def chromaticNumber {h : ℕ} (H : SimpleGraph (Fin h)) : ℕ :=
  sInf { k : ℕ | ∃ c : Fin h → Fin k, ∀ u v : Fin h, H.Adj u v → c u ≠ c v }

/-- Number of labeled copies (injective graph homomorphisms) of H in G. -/
noncomputable def numCopies {h n : ℕ} (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (fun φ : Fin h ↪ Fin n => ∀ u v : Fin h, H.Adj u v → G.Adj (φ u) (φ v))).card

/-- A graph G on Fin n can be made r-partite by removing at most B edges. -/
def AlmostRPartite {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (B : ℝ) : Prop :=
  ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧
    (∃ c : Fin n → Fin r, ∀ u v : Fin n, G'.Adj u v → c u ≠ c v) ∧
    ((G.edgeFinset \ G'.edgeFinset).card : ℝ) ≤ B

/-- Proposition 7.4 of arXiv:1204.6530v2 (stability + graph removal lemma):
For every graph H and every δ > 0, there exists ε > 0 such that for every n ∈ ℕ
and every n-vertex graph G with e(G) ≥ (1 - 1 / (χ(H) - 1) - ε) * Nat.choose n 2,
either G can be made (χ(H) - 1)-partite by removing at most δ * n^2 edges, or G
contains at least ε * n^v(H) copies of H. -/
def claim_1 : Prop :=
  ∀ (h : ℕ) (H : SimpleGraph (Fin h)) (δ : ℝ), 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (1 - 1 / ((chromaticNumber H : ℝ) - 1) - ε) * (Nat.choose n 2 : ℝ) ≤
          (G.edgeFinset.card : ℝ) →
        AlmostRPartite G (chromaticNumber H - 1) (δ * (n : ℝ) ^ 2) ∨
          ε * (n : ℝ) ^ h ≤ (numCopies H G : ℝ)

end Audit.A4253s50
