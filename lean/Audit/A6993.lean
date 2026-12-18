import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6993

open Classical

-- Shared conventions for arXiv 1607.03015 (Merging the A- and Q-spectral theories).
-- A_alpha(G) = alpha * D(G) + (1 - alpha) * A(G), equation (1) of the paper.
noncomputable def aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) : Matrix V V ℝ :=
  alpha • G.degMatrix ℝ + (1 - alpha) • G.adjMatrix ℝ

theorem aMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) :
    (aMatrix G alpha).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact ((SimpleGraph.isSymm_degMatrix ℝ G).smul alpha).add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1 - alpha))

-- Eigenvalues as a set: the spectrum of a real matrix.
noncomputable def eigenSet {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Set ℝ :=
  {mu : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = mu • x}

noncomputable def lambdaMax {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup (eigenSet M)

noncomputable def lambdaMin {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sInf (eigenSet M)

noncomputable def lambdaMaxG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) : ℝ := lambdaMax (aMatrix G alpha)

noncomputable def lambdaMinG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) : ℝ := lambdaMin (aMatrix G alpha)

-- The k-th largest eigenvalue, index 0 first, multiplicity counted (Fin (card V)).
noncomputable def lambdaKG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (k : Fin (Fintype.card V)) : ℝ :=
  (aMatrix_isHermitian G alpha).eigenvalues₀ k

def unitLen {V : Type*} [Fintype V] (x : V → ℝ) : Prop := ∑ i, (x i) ^ 2 = 1

def vectorFor {V : Type*} [Fintype V] (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def quadratic {V : Type*} [Fintype V] (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, M.mulVec x i * x i
noncomputable def componentLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (alpha : ℝ) : ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  lambdaMax (aMatrix C.toSimpleGraph alpha)

noncomputable def componentLambdaMin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (alpha : ℝ) : ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  lambdaMin (aMatrix C.toSimpleGraph alpha)

noncomputable def degreeList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map (fun v => G.degree v)).sort (fun a b => b ≤ a)

theorem degreeList_length {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeList G).length = Fintype.card V := by simp [degreeList]

noncomputable def degreeK {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℕ :=
  (degreeList G).get (by rw [degreeList_length]; exact k)

theorem adjMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact SimpleGraph.isSymm_adjMatrix (α := ℝ) G

noncomputable def lambdaKAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℝ :=
  (adjMatrix_isHermitian G).eigenvalues₀ k

def joinGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (G.sum H)ᶜ

noncomputable def joinQuotientMatrix (r1 r2 n1 n2 alpha : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = 0 then (if j = 0 then r1 + alpha * n2 else (1 - alpha) ^ 2 * n1 * n2)
    else (if j = 0 then 1 else r2 + alpha * n1)

def switchEdge {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v w : V) :
    SimpleGraph V :=
  SimpleGraph.mk (fun x y => x ≠ y ∧
    ((G.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, w)))
    (symm := ⟨by
      intro x y h
      rcases h with ⟨hxy, h | h⟩
      · exact ⟨Ne.symm hxy, Or.inl ⟨G.adj_symm h.1, by simpa [Sym2.eq_swap] using h.2⟩⟩
      · exact ⟨Ne.symm hxy, Or.inr (by simpa [Sym2.eq_swap] using h)⟩⟩)
    (loopless := ⟨by
      intro x h
      exact h.1 rfl⟩)

noncomputable def neighborDegreeSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)

noncomputable def merrisRow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (u : V) : ℝ :=
  alpha * (G.degree u : ℝ) + (1 - alpha) * neighborDegreeSum G u / (G.degree u : ℝ)

noncomputable def edgeTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (alpha : ℝ) (u v : V) : ℝ :=
  alpha * (G.degree u : ℝ) + (1 - alpha) * (G.degree v : ℝ)

def edgePairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p => G.Adj p.1 p.2)

def HasNonnegEigen {V : Type*} [Fintype V] (M : Matrix V V ℝ) (mu : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ (∀ v, 0 ≤ x v) ∧ M.mulVec x = mu • x

def positiveSet {V : Type*} (x : V → ℝ) : Set V := {v | 0 < x v}

noncomputable def subgraphLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) (alpha : ℝ) : ℝ :=
  letI : Fintype H.verts := Fintype.ofFinite H.verts
  letI : DecidableEq H.verts := Classical.decEq H.verts
  letI : DecidableRel H.coe.Adj := Classical.decRel _
  lambdaMax (aMatrix H.coe alpha)

def componentRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (d : ℕ) : Prop :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  C.toSimpleGraph.IsRegularOfDegree d
-- Proposition 3.1 (Rayleigh principle).
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    IsGreatest {s : ℝ | ∃ x : V → ℝ, unitLen x ∧ quadratic (aMatrix G alpha) x = s}
      (lambdaMaxG G alpha) ∧
    IsLeast {s : ℝ | ∃ x : V → ℝ, unitLen x ∧ quadratic (aMatrix G alpha) x = s}
      (lambdaMinG G alpha) ∧
    ∀ x : V → ℝ, unitLen x →
      (lambdaMaxG G alpha = quadratic (aMatrix G alpha) x ↔
        vectorFor (aMatrix G alpha) (lambdaMaxG G alpha) x) ∧
      (lambdaMinG G alpha = quadratic (aMatrix G alpha) x ↔
        vectorFor (aMatrix G alpha) (lambdaMinG G alpha) x)

-- Proposition 3.2 (component-wise extrema).
def claim_2 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha < 1 →
    IsGreatest (Set.range fun C : G.ConnectedComponent => componentLambdaMax G C alpha)
      (lambdaMaxG G alpha) ∧
    IsLeast (Set.range fun C : G.ConnectedComponent => componentLambdaMin G C alpha)
      (lambdaMinG G alpha)

-- Proposition 3.3 (monotonicity in alpha).
def claim_3 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha beta : ℝ), alpha ≤ 1 → beta < alpha → 0 ≤ beta →
    ∀ k : Fin (Fintype.card V), lambdaKG G beta k ≤ lambdaKG G alpha k ∧
      (G.Connected → ¬ (k.val = 0 ∧ ∃ d : ℕ, G.IsRegularOfDegree d) →
        lambdaKG G beta k < lambdaKG G alpha k)

-- Proposition 3.4 (Lipschitz continuity, convexity and concavity).
def claim_4 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    (∀ k : Fin (Fintype.card V), ∃ K : NNReal,
      LipschitzOnWith K (fun alpha => lambdaKG G alpha k) (Set.Icc 0 1)) ∧
    ConvexOn ℝ (Set.Icc 0 1) (fun alpha => lambdaMaxG G alpha) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun alpha => lambdaMinG G alpha)

-- Proposition 3.5 (positive semidefiniteness for alpha > 1/2).
def claim_5 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 1 / 2 < alpha → alpha ≤ 1 →
    (aMatrix G alpha).PosSemidef ∧
      ((∀ v : V, 0 < G.degree v) → (aMatrix G alpha).PosDef)
-- Proposition 3.6 (regular graphs and chromatic number).
def claim_6 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (alpha : ℝ), G.IsRegularOfDegree d → G.chromaticNumber = (r : ℕ∞) →
    0 ≤ alpha → alpha < 1 / (r : ℝ) → ¬ (aMatrix G alpha).PosSemidef

-- Proposition 3.7 (degree bounds).
def claim_7 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    (∀ k : Fin (Fintype.card V), lambdaKG G alpha k ≤ (degreeK G k : ℝ)) ∧
    lambdaMaxG G alpha ≤ (G.maxDegree : ℝ)

-- Proposition 3.8 (Weyl-type interpolation bounds).
def claim_8 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 → ∀ k : Fin (Fintype.card V),
      alpha * (G.minDegree : ℝ) + (1 - alpha) * lambdaKAdj G k ≤ lambdaKG G alpha k ∧
      lambdaKG G alpha k ≤ alpha * (G.maxDegree : ℝ) + (1 - alpha) * lambdaKAdj G k

-- Proposition 3.9 (tight lower bound on the spectral radius).
def claim_9 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    let d : ℝ := (G.maxDegree : ℝ)
    let b : ℝ := (alpha * (d + 1) +
      Real.sqrt (alpha ^ 2 * (d + 1) ^ 2 + 4 * d * (1 - 2 * alpha))) / 2
    b ≤ lambdaMaxG G alpha ∧
      (G.Connected → (lambdaMaxG G alpha = b ↔ ∃ c : V, G = SimpleGraph.starGraph c))

-- Corollary 3.10 (simplified lower bounds).
def claim_10 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    (alpha ≤ 1 / 2 → alpha * ((G.maxDegree : ℝ) + 1) ≤ lambdaMaxG G alpha) ∧
    (1 / 2 ≤ alpha → alpha < 1 →
      alpha * (G.maxDegree : ℝ) + 1 - alpha ≤ lambdaMaxG G alpha)
-- Proposition 4.1 (Perron-Frobenius properties of the spectral radius).
def claim_11 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha < 1 →
    ∀ x : V → ℝ, HasNonnegEigen (aMatrix G alpha) (lambdaMaxG G alpha) x →
      (G.Connected →
        (∀ v : V, 0 < x v) ∧
        (∀ y : V → ℝ, HasNonnegEigen (aMatrix G alpha) (lambdaMaxG G alpha) y →
          ∃ c : ℝ, c ≠ 0 ∧ y = c • x)) ∧
      (¬ G.Connected →
        ∀ C : (G.induce (positiveSet x)).ConnectedComponent,
          (∃ C' : G.ConnectedComponent,
            (C' : Set V) = Subtype.val '' (C : Set (positiveSet x))) ∧
          componentLambdaMax (G.induce (positiveSet x)) C alpha = lambdaMaxG G alpha) ∧
      (G.Connected →
        ∀ (mu : ℝ) (y : V → ℝ), HasNonnegEigen (aMatrix G alpha) mu y →
          mu = lambdaMaxG G alpha) ∧
      (G.Connected →
        ∀ H : G.Subgraph, H.verts.Nonempty → H ≠ ⊤ →
          subgraphLambdaMax G H alpha < lambdaMaxG G alpha)

-- Proposition 4.2 (join of two regular graphs).
def claim_12 : Prop :=
  ∀ (V W : Type*) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (r s : ℕ),
    G.IsRegularOfDegree r → H.IsRegularOfDegree s →
    ∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      lambdaMaxG (joinGraph G H) alpha =
        lambdaMax (joinQuotientMatrix (r : ℝ) (s : ℝ)
          (Fintype.card V : ℝ) (Fintype.card W : ℝ) alpha)

-- Proposition 4.3 (the edge move increases the spectral radius).
def claim_13 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha < 1 → ∀ u v w : V,
      G.Adj u v → ¬ G.Adj u w →
      ∀ x : V → ℝ, unitLen x → vectorFor (aMatrix G alpha) (lambdaMaxG G alpha) x →
        0 < x u →
        quadratic (aMatrix (switchEdge G u v w) alpha) x ≥
          quadratic (aMatrix G alpha) x →
        lambdaMaxG (switchEdge G u v w) alpha > lambdaMaxG G alpha

-- Proposition 4.4 (equivalent vertices have equal entries in a Perron vector).
def claim_14 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha < 1 → G.Connected →
    ∀ u v : V, (∃ e : G ≃g G, e u = v) →
      ∀ x : V → ℝ, vectorFor (aMatrix G alpha) (lambdaMaxG G alpha) x → x u = x v

-- Corollary 4.5 (eigenvectors are constant on equivalence classes).
def claim_15 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha < 1 → G.Connected →
    ∀ x : V → ℝ, vectorFor (aMatrix G alpha) (lambdaMaxG G alpha) x →
      ∀ u v : V, (∃ e : G ≃g G, e u = v) → x u = x v
-- Proposition 4.6 (bounds relating the spectral radii of A and A_alpha).
def claim_16 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    lambdaMax (G.adjMatrix ℝ) ≤ lambdaMaxG G alpha ∧
    lambdaMaxG G alpha ≤ alpha * (G.maxDegree : ℝ) + (1 - alpha) * lambdaMax (G.adjMatrix ℝ) ∧
    (lambdaMaxG G alpha = lambdaMax (G.adjMatrix ℝ) →
      ∃ C : G.ConnectedComponent, ∃ d : ℕ, componentRegular G C d ∧
        (d : ℝ) = lambdaMax (G.adjMatrix ℝ)) ∧
    (lambdaMaxG G alpha = alpha * (G.maxDegree : ℝ) + (1 - alpha) * lambdaMax (G.adjMatrix ℝ) ↔
      ∃ C : G.ConnectedComponent, componentRegular G C G.maxDegree)

-- Corollary 4.7 (lower bounds from degrees and edges).
def claim_17 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    Real.sqrt ((1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ 2) ≤
      lambdaMaxG G alpha ∧
    2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ≤ lambdaMaxG G alpha ∧
    (lambdaMaxG G alpha = 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) ↔
      ∃ d : ℕ, G.IsRegularOfDegree d) ∧
    (0 < alpha →
      (lambdaMaxG G alpha =
        Real.sqrt ((1 / (Fintype.card V : ℝ)) * ∑ u : V, (G.degree u : ℝ) ^ 2) ↔
        ∃ d : ℕ, G.IsRegularOfDegree d))

-- Proposition 4.8 (Merris-type bounds).
def claim_18 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v : V, 0 < G.degree v) →
    ∀ alpha : ℝ, 0 ≤ alpha → alpha ≤ 1 →
      lambdaMaxG G alpha ≤ Finset.univ.sup' Finset.univ_nonempty (merrisRow G alpha) ∧
      Finset.univ.inf' Finset.univ_nonempty (merrisRow G alpha) ≤ lambdaMaxG G alpha ∧
      (1 / 2 < alpha → alpha < 1 → G.Connected →
        (lambdaMaxG G alpha = Finset.univ.sup' Finset.univ_nonempty (merrisRow G alpha) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d) ∧
        (lambdaMaxG G alpha = Finset.univ.inf' Finset.univ_nonempty (merrisRow G alpha) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d))

-- Corollary 4.9 (bounds over edges).
def claim_19 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 → ∀ hE : (edgePairs G).Nonempty,
      lambdaMaxG G alpha ≤ (edgePairs G).sup' hE (fun p => edgeTerm G alpha p.1 p.2) ∧
      (edgePairs G).inf' hE (fun p => edgeTerm G alpha p.1 p.2) ≤ lambdaMaxG G alpha

-- Proposition 4.10 (bounds in terms of degree squares and 2-walks).
def claim_20 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (alpha : ℝ), 0 ≤ alpha → alpha ≤ 1 →
    (lambdaMaxG G alpha) ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun k => alpha * (G.degree k : ℝ) ^ 2 + (1 - alpha) * neighborDegreeSum G k) ∧
    Finset.univ.inf' Finset.univ_nonempty
        (fun k => alpha * (G.degree k : ℝ) ^ 2 + (1 - alpha) * neighborDegreeSum G k) ≤
      (lambdaMaxG G alpha) ^ 2

end Audit.A6993
