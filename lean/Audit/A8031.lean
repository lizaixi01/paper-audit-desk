import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8031

open Matrix Polynomial

/-- Adjacency matrix over the complex numbers. -/
noncomputable def adjC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℂ :=
  by classical exact G.adjMatrix ℂ

/-- Characteristic polynomial of a graph. -/
noncomputable def charC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial ℂ :=
  (adjC G).charpoly

/-- Adjacency matrix of the corona. -/
noncomputable def coronaAdj {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Matrix (V ⊕ (V × W)) (V ⊕ (V × W)) ℂ :=
  by
    classical
    exact fun x y =>
      match x, y with
      | Sum.inl i, Sum.inl j => adjC G i j
      | Sum.inl i, Sum.inr (j, _) => if i = j then 1 else 0
      | Sum.inr (i, _), Sum.inl j => if i = j then 1 else 0
      | Sum.inr (i, k), Sum.inr (j, l) => if i = j then adjC H k l else 0

noncomputable def coronaChar {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Polynomial ℂ := (coronaAdj G H).charpoly

/-- Multiset of roots of a complex polynomial, i.e. the spectrum with multiplicities. -/
noncomputable def specPoly (p : Polynomial ℂ) : Multiset ℂ := p.roots

/-- The spectra of the subgraphs obtained by deleting a path from H, for paths with fixed
source i and target j. By Schwenk's theorem these are the terms of the (i,j) cofactor of
the characteristic matrix of H. -/
noncomputable def delPathSpec {n : ℕ} (H : SimpleGraph (Fin n)) (i j : Fin n) :
    Multiset (Multiset ℂ) :=
  by
    classical
    exact (Finset.univ : Finset (H.Path i j)).val.map
      (fun P => specPoly (charC (H.induce ((P.val.support.toFinset : Finset (Fin n)) : Set (Fin n))ᶜ)))

/-- Corollary 2.3: the spectrum of the corona G o H is determined by the spectrum of G and
the spectra of the subgraphs of H obtained by deleting paths from H. -/
def claim_2 : Prop :=
  ∀ (m n : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) (H₁ H₂ : SimpleGraph (Fin n)),
    specPoly (charC G₁) = specPoly (charC G₂) →
    (∀ i j, delPathSpec H₁ i j = delPathSpec H₂ i j) →
    specPoly (coronaChar G₁ H₁) = specPoly (coronaChar G₂ H₂)

end Audit.A8031
