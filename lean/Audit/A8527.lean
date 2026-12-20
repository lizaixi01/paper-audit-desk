import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8527

open Matrix Polynomial

-- Adjacency matrix over the complex numbers.
noncomputable def adjC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℂ :=
  by classical exact G.adjMatrix ℂ

-- Characteristic polynomial of a graph, encoding its spectrum with multiplicities.
noncomputable def charC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Polynomial ℂ :=
  (adjC G).charpoly

-- Adjacency matrix of the corona: one copy of H attached to each vertex of G,
-- with every vertex of the copy joined to the corresponding vertex of G.
noncomputable def coronaAdj {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Matrix (V ⊕ (V × W)) (V ⊕ (V × W)) ℂ :=
  by
    classical
    exact fun x y =>
      match x, y with
      | Sum.inl i, Sum.inl j => adjC G i j
      | Sum.inl i, Sum.inr (j, _) => if i = j then 1 else 0
      | Sum.inr (i, _), Sum.inl j => if i = j then 1 else 0
      | Sum.inr (i, k), Sum.inr (j, l) => if i = j then adjC H k l else 0

-- Characteristic polynomial of the corona graph.
noncomputable def coronaChar {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) : Polynomial ℂ :=
  (coronaAdj G H).charpoly

-- Corollary 2.3 as printed: the spectrum of the corona is determined by the
-- spectrum of G and the spectra of the proper subgraphs of H.  Here the
-- spectra are characteristic polynomials, and the proper subgraphs of H are
-- the induced subgraphs on proper vertex subsets, labelled by the subset.
-- The subgraphs obtained by deleting the vertices of a path from H are among
-- these proper induced subgraphs.
def claim_2 : Prop :=
  ∀ (m n : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) (H₁ H₂ : SimpleGraph (Fin n)),
    charC G₁ = charC G₂ →
    (∀ S : Finset (Fin n), S ≠ Finset.univ →
      charC (H₁.induce {x : Fin n | x ∈ S}) = charC (H₂.induce {x : Fin n | x ∈ S})) →
    coronaChar G₁ H₁ = coronaChar G₂ H₂

end Audit.A8527
