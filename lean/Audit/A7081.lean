import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7081

open Matrix Polynomial

/-- Adjacency matrix over the complex numbers. -/
noncomputable def adjC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Matrix V V ℂ :=
  by classical exact G.adjMatrix ℂ

/-- Characteristic polynomial of a graph. -/
noncomputable def charC {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Polynomial ℂ :=
  (adjC G).charpoly

/-- Coronal: sum of the entries of (X I - B) inverse, as a rational function. -/
noncomputable def coronal {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : RatFunc ℂ :=
  ∑ i, ∑ j, (scalar V (RatFunc.X : RatFunc ℂ) - (adjC H).map (algebraMap ℂ (RatFunc ℂ)))⁻¹ i j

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

noncomputable def toRF (p : Polynomial ℂ) : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) p

/-- Multiset of roots of a complex polynomial. -/
noncomputable def specPoly (p : Polynomial ℂ) : Multiset ℂ := p.roots

/-- Every root repeated m times. -/
noncomputable def repMult (m : ℕ) (s : Multiset ℂ) : Multiset ℂ := s.bind fun x => Multiset.replicate m x

/-- Degree of a vertex. -/
noncomputable def deg {n : ℕ} (H : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  by classical exact Fintype.card {w : Fin n // H.Adj v w}

/-- The graph is regular of degree r. -/
def IsReg {n : ℕ} (H : SimpleGraph (Fin n)) (r : ℕ) : Prop := ∀ v, deg H v = r

/-- Elementary symmetric polynomial of degree j in the part sizes. -/
def Cj {k : ℕ} (nn : Fin k → ℕ) (j : ℕ) : ℕ :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ S, nn i

def claim_1 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    toRF (coronaChar G H) =
      (toRF (charC H)) ^ m * Polynomial.aeval (RatFunc.X - coronal H) (charC G) ∧
    ∀ (G' : SimpleGraph (Fin m)) (H' : SimpleGraph (Fin n)),
      charC G' = charC G → charC H' = charC H → coronal H' = coronal H →
      coronaChar G' H' = coronaChar G H

def claim_3 : Prop :=
  ∀ (n r : ℕ) (H : SimpleGraph (Fin n)), 0 < n → IsReg H r →
    coronal H = (n : RatFunc ℂ) / (RatFunc.X - (r : RatFunc ℂ)) ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      specPoly (coronaChar G H) =
        repMult m ((specPoly (charC H)).filter (fun x => x ≠ (r : ℂ))) +
        (specPoly (charC G)).bind (fun μ =>
          (Polynomial.X ^ 2 - Polynomial.C (μ + (r : ℂ)) * Polynomial.X +
            Polynomial.C (μ * (r : ℂ) - (n : ℂ))).roots)

def claim_4 : Prop :=
  ∀ (n r₁ r₂ : ℕ) (H₁ H₂ : SimpleGraph (Fin n)),
    IsReg H₁ r₁ → IsReg H₂ r₂ →
    charC H₁ = charC H₂ → coronal H₁ = coronal H₂

def claim_5 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    coronal (completeBipartiteGraph (Fin p) (Fin q)) =
      (((p + q : ℕ) : RatFunc ℂ) * RatFunc.X + 2 * ((p * q : ℕ) : RatFunc ℂ)) /
        (RatFunc.X ^ 2 - ((p * q : ℕ) : RatFunc ℂ)) ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      specPoly (coronaChar G (completeBipartiteGraph (Fin p) (Fin q))) =
        Multiset.replicate (m * (p + q - 2)) 0 +
        (specPoly (charC G)).bind (fun μ =>
          (Polynomial.X ^ 3 - Polynomial.C μ * Polynomial.X ^ 2 -
            Polynomial.C (((p + q + p * q : ℕ) : ℂ)) * Polynomial.X +
            Polynomial.C (((p * q : ℕ) : ℂ) * (μ - 2))).roots)

def claim_6 : Prop :=
  ∀ (k : ℕ) (nn : Fin k → ℕ), 0 < k → (∀ i, 0 < nn i) →
    coronal (SimpleGraph.completeMultipartiteGraph (fun i : Fin k => Fin (nn i))) =
      ((∏ i : Fin k, ((nn i : RatFunc ℂ) + RatFunc.X)) /
        (∑ j : Fin k, (nn j : RatFunc ℂ) *
          ∏ i ∈ Finset.univ.erase j, ((nn i : RatFunc ℂ) + RatFunc.X)) - 1)⁻¹ ∧
    coronal (SimpleGraph.completeMultipartiteGraph (fun i : Fin k => Fin (nn i))) =
      (∑ j ∈ Finset.Icc 1 k, (j : RatFunc ℂ) * (Cj nn j : RatFunc ℂ) * RatFunc.X ^ (k - j)) /
      (RatFunc.X ^ k -
        ∑ j ∈ Finset.Icc 2 k, ((j - 1 : ℕ) : RatFunc ℂ) * (Cj nn j : RatFunc ℂ) * RatFunc.X ^ (k - j))

def claim_7 : Prop :=
  ∀ n : ℕ,
    coronal (SimpleGraph.pathGraph n) =
      ((n : RatFunc ℂ) * toRF (charC (SimpleGraph.pathGraph n)) -
        (2 : RatFunc ℂ) * (∑ j ∈ Finset.range n, toRF (charC (SimpleGraph.pathGraph j)))) /
      ((RatFunc.X - 2) * toRF (charC (SimpleGraph.pathGraph n)))

def claim_8 : Prop :=
  (∀ (m : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) (n : ℕ) (H : SimpleGraph (Fin n)),
    charC G₁ = charC G₂ → coronaChar G₁ H = coronaChar G₂ H) ∧
  (∀ (m : ℕ) (G : SimpleGraph (Fin m)) (n : ℕ) (H₁ H₂ : SimpleGraph (Fin n)),
    charC H₁ = charC H₂ → coronal H₁ = coronal H₂ → coronaChar G H₁ = coronaChar G H₂)
/-- The (i,j) entry of the adjugate of X I - B; by Schwenk's theorem this is the sum
of the characteristic polynomials of the subgraphs obtained by deleting paths from i to j. -/
noncomputable def cofSum {n : ℕ} (H : SimpleGraph (Fin n)) (i j : Fin n) : Polynomial ℂ :=
  (scalar (Fin n) (Polynomial.X : Polynomial ℂ) - (adjC H).map (algebraMap ℂ (Polynomial ℂ))).adjugate i j

def claim_2 : Prop :=
  ∀ (m n : ℕ) (G₁ G₂ : SimpleGraph (Fin m)) (H₁ H₂ : SimpleGraph (Fin n)),
    charC G₁ = charC G₂ → charC H₁ = charC H₂ →
    (∀ i j, cofSum H₁ i j = cofSum H₂ i j) →
    coronaChar G₁ H₁ = coronaChar G₂ H₂

end Audit.A7081
