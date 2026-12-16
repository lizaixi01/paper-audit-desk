import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Star

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5417

open scoped NNReal

open Matrix

noncomputable def aMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : Matrix V V ℝ :=
  α • SimpleGraph.degMatrix ℝ G + (1 - α) • SimpleGraph.adjMatrix ℝ G

theorem aMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (aMatrix G α).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact (SimpleGraph.isSymm_degMatrix ℝ G).smul α |>.add
    ((SimpleGraph.isSymm_adjMatrix (α := ℝ) G).smul (1 - α))

noncomputable def eigenList {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) : List ℝ :=
  (Finset.univ.val.map hM.eigenvalues).sort (fun a b => b ≤ a)

theorem eigenList_length {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) :
    (eigenList M hM).length = Fintype.card V := by
  simp [eigenList]

noncomputable def lambdaK {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (hM : M.IsHermitian) (k : Fin (Fintype.card V)) : ℝ :=
  (eigenList M hM).get (by rw [eigenList_length]; exact k)

noncomputable def eigenSet {V : Type*} [Fintype V] (M : Matrix V V ℝ) : Set ℝ :=
  {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = μ • x}

noncomputable def lambdaMax {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sSup (eigenSet M)

noncomputable def lambdaMin {V : Type*} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  sInf (eigenSet M)

noncomputable def lambdaKG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (k : Fin (Fintype.card V)) : ℝ :=
  lambdaK (aMatrix G α) (aMatrix_isHermitian G α) k

noncomputable def lambdaMaxG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  lambdaMax (aMatrix G α)

noncomputable def lambdaMinG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  lambdaMin (aMatrix G α)

noncomputable def qform {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  dotProduct x (M.mulVec x)

def IsUnitVec {V : Type*} [Fintype V] (x : V → ℝ) : Prop :=
  ∑ v, (x v) ^ 2 = 1

noncomputable def degreeList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map (fun v => G.degree v)).sort (fun a b => b ≤ a)

theorem degreeList_length {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeList G).length = Fintype.card V := by
  simp [degreeList]

noncomputable def degreeK {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℕ :=
  (degreeList G).get (by rw [degreeList_length]; exact k)

noncomputable def componentLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (α : ℝ) : ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  lambdaMax (aMatrix C.toSimpleGraph α)

noncomputable def componentLambdaMin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (α : ℝ) : ℝ :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  lambdaMin (aMatrix C.toSimpleGraph α)

def joinGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) :=
  SimpleGraph.mk (fun x y => match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr a, Sum.inr b => H.Adj a b
    | _, _ => True)
    (symm := ⟨by
      intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl b => exact G.adj_symm h
        | inr b => trivial
      | inr a =>
        cases y with
        | inl b => trivial
        | inr b => exact H.adj_symm h⟩)
    (loopless := ⟨by
      intro x h
      cases x with
      | inl a => exact G.irrefl h
      | inr a => exact H.irrefl h⟩)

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
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u : V) : ℝ :=
  α * (G.degree u : ℝ) + (1 - α) * neighborDegreeSum G u / (G.degree u : ℝ)

noncomputable def secondBoundTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u : V) : ℝ :=
  α * (G.degree u : ℝ) ^ 2 + (1 - α) * neighborDegreeSum G u

noncomputable def edgeTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (u v : V) : ℝ :=
  α * (G.degree u : ℝ) + (1 - α) * (G.degree v : ℝ)

def HasNonnegEigen {V : Type*} [Fintype V] (M : Matrix V V ℝ) (μ : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ (∀ v, 0 ≤ x v) ∧ M.mulVec x = μ • x

def positiveSet {V : Type*} (x : V → ℝ) : Set V := {v | 0 < x v}

theorem adjMatrix_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (SimpleGraph.adjMatrix ℝ G).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact SimpleGraph.isSymm_adjMatrix (α := ℝ) G

noncomputable def lambdaKAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℝ :=
  lambdaK (SimpleGraph.adjMatrix ℝ G) (adjMatrix_isHermitian G) k

noncomputable def subgraphLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) (α : ℝ) : ℝ :=
  letI : Fintype H.verts := Fintype.ofFinite H.verts
  letI : DecidableEq H.verts := Classical.decEq H.verts
  letI : DecidableRel H.coe.Adj := Classical.decRel _
  lambdaMax (aMatrix H.coe α)

def componentRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent) (d : ℕ) : Prop :=
  letI : Fintype C := Fintype.ofFinite C
  letI : DecidableEq C := Classical.decEq C
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  C.toSimpleGraph.IsRegularOfDegree d

noncomputable def joinQuotientMatrix (r1 r2 n1 n2 α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r1 + α * n2, (1 - α) ^ 2 * n1 * n2;
     1, r2 + α * n1]

def edgePairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter (fun p => G.Adj p.1 p.2)

def claim_1 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      lambdaMaxG G α = sSup {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧
        r = qform (aMatrix G α) x} ∧
      lambdaMinG G α = sInf {r : ℝ | ∃ x : V → ℝ, IsUnitVec x ∧
        r = qform (aMatrix G α) x} ∧
      ∀ x : V → ℝ, IsUnitVec x →
        (lambdaMaxG G α = qform (aMatrix G α) x ↔
          (aMatrix G α).mulVec x = lambdaMaxG G α • x) ∧
        (lambdaMinG G α = qform (aMatrix G α) x ↔
          (aMatrix G α).mulVec x = lambdaMinG G α • x)

def claim_2 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α < 1 →
      (∀ C : G.ConnectedComponent, componentLambdaMax G C α ≤ lambdaMaxG G α) ∧
      (∃ C : G.ConnectedComponent, componentLambdaMax G C α = lambdaMaxG G α) ∧
      (∀ C : G.ConnectedComponent, lambdaMinG G α ≤ componentLambdaMin G C α) ∧
      (∃ C : G.ConnectedComponent, lambdaMinG G α = componentLambdaMin G C α)

def claim_3 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α β : ℝ, 0 ≤ β → β ≤ α → α ≤ 1 →
      ∀ k : Fin (Fintype.card V),
        lambdaKG G β k ≤ lambdaKG G α k ∧
        (G.Connected →
          lambdaKG G β k < lambdaKG G α k ∨
          (k.val = 0 ∧ ∃ d : ℕ, G.IsRegularOfDegree d))

def claim_4 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    (∀ k : Fin (Fintype.card V), ∃ L : ℝ≥0,
      LipschitzOnWith L (fun α => lambdaKG G α k) (Set.Icc 0 1)) ∧
    ConvexOn ℝ (Set.Icc 0 1) (fun α => lambdaMaxG G α) ∧
    ConcaveOn ℝ (Set.Icc 0 1) (fun α => lambdaMinG G α)

def claim_5 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 1 / 2 < α → α ≤ 1 →
      (aMatrix G α).PosSemidef ∧
      ((∀ v : V, ∃ w : V, G.Adj v w) → (aMatrix G α).PosDef)

def claim_6 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, (∃ d : ℕ, G.IsRegularOfDegree d) →
      G.chromaticNumber ≠ ⊤ → 0 < G.chromaticNumber.toNat →
      α < 1 / (G.chromaticNumber.toNat : ℝ) →
      ¬ (aMatrix G α).PosSemidef

def claim_7 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    (∀ α : ℝ, ∀ k : Fin (Fintype.card V),
      lambdaKG G α k ≤ (degreeK G k : ℝ)) ∧
    (∀ α : ℝ, lambdaMaxG G α ≤ (G.maxDegree : ℝ))

def claim_8 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ k : Fin (Fintype.card V),
      α * (G.minDegree : ℝ) + (1 - α) * lambdaKAdj G k ≤ lambdaKG G α k ∧
      lambdaKG G α k ≤ α * (G.maxDegree : ℝ) + (1 - α) * lambdaKAdj G k

def claim_9 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let Δ : ℝ := G.maxDegree
      (1 / 2) * (α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α)))
        ≤ lambdaMaxG G α ∧
      (G.Connected →
        (lambdaMaxG G α =
          (1 / 2) * (α * (Δ + 1) + Real.sqrt (α ^ 2 * (Δ + 1) ^ 2 + 4 * Δ * (1 - 2 * α))) ↔
          ∃ r : V, G = SimpleGraph.starGraph r ∧ Fintype.card V = G.maxDegree + 1))

def claim_10 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ,
      (0 ≤ α → α ≤ 1 / 2 → α * ((G.maxDegree : ℝ) + 1) ≤ lambdaMaxG G α) ∧
      (1 / 2 ≤ α → α < 1 → α * (G.maxDegree : ℝ) + 1 - α ≤ lambdaMaxG G α)

def claim_11 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α < 1 →
      ∀ x : V → ℝ, HasNonnegEigen (aMatrix G α) (lambdaMaxG G α) x →
        (G.Connected →
          (∀ v : V, 0 < x v) ∧
          (∀ y : V → ℝ, HasNonnegEigen (aMatrix G α) (lambdaMaxG G α) y →
            ∃ c : ℝ, c ≠ 0 ∧ y = c • x)) ∧
        (¬ G.Connected →
          let P : Set V := positiveSet x
          letI : Fintype P := Fintype.ofFinite P
          letI : DecidableEq P := Classical.decEq P
          letI : DecidableRel (G.induce P).Adj := Classical.decRel _
          ∀ C : (G.induce P).ConnectedComponent,
            Maximal (fun s : Set V => (G.induce s).Connected) (Subtype.val '' C.supp) ∧
            componentLambdaMax (G.induce P) C α = lambdaMaxG G α) ∧
        (G.Connected →
          ∀ μ : ℝ, ∀ y : V → ℝ, HasNonnegEigen (aMatrix G α) μ y →
            μ = lambdaMaxG G α) ∧
        (G.Connected →
          ∀ H : G.Subgraph, H.verts ≠ Set.univ →
            subgraphLambdaMax G H α < lambdaMaxG G α)

def claim_12 : Prop :=
  ∀ (V W : Type*) (instFV : Fintype V) (instFW : Fintype W)
    (instNV : Nonempty V) (instNW : Nonempty W)
    (instDV : DecidableEq V) (instDW : DecidableEq W)
    (G : SimpleGraph V) (H : SimpleGraph W)
    (instAdjG : DecidableRel G.Adj) (instAdjH : DecidableRel H.Adj),
    letI : Fintype V := instFV
    letI : Fintype W := instFW
    letI : Nonempty V := instNV
    letI : Nonempty W := instNW
    letI : DecidableEq V := instDV
    letI : DecidableEq W := instDW
    letI : DecidableRel G.Adj := instAdjG
    letI : DecidableRel H.Adj := instAdjH
    letI : G.LocallyFinite := fun v => Fintype.ofFinite (G.neighborSet v)
    letI : H.LocallyFinite := fun v => Fintype.ofFinite (H.neighborSet v)
    letI : DecidableRel (joinGraph G H).Adj := Classical.decRel _
    ∀ (r1 r2 : ℕ), G.IsRegularOfDegree r1 → H.IsRegularOfDegree r2 →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        lambdaMaxG (joinGraph G H) α =
          lambdaMax (joinQuotientMatrix (r1 : ℝ) (r2 : ℝ)
            (Fintype.card V : ℝ) (Fintype.card W : ℝ) α)

def claim_13 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ u v w : V,
      letI : DecidableRel (switchEdge G u v w).Adj := Classical.decRel _
      G.Adj u v → ¬ G.Adj u w →
      ∀ x : V → ℝ, IsUnitVec x →
        (aMatrix G α).mulVec x = lambdaMaxG G α • x → 0 < x u →
        qform (aMatrix (switchEdge G u v w) α) x ≥ qform (aMatrix G α) x →
        lambdaMaxG (switchEdge G u v w) α > lambdaMaxG G α

def claim_14 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → G.Connected →
      ∀ u v : V, (∃ e : G ≃g G, e u = v) →
        ∀ x : V → ℝ, (aMatrix G α).mulVec x = lambdaMaxG G α • x → x u = x v

def claim_15 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → G.Connected →
      ∀ u v : V, (∃ e : G ≃g G, e u = v) →
        ∀ x : V → ℝ, (aMatrix G α).mulVec x = lambdaMaxG G α • x → x u = x v

def claim_16 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      lambdaMax (SimpleGraph.adjMatrix ℝ G) ≤ lambdaMaxG G α ∧
      lambdaMaxG G α ≤ α * (G.maxDegree : ℝ) +
        (1 - α) * lambdaMax (SimpleGraph.adjMatrix ℝ G) ∧
      (lambdaMaxG G α = lambdaMax (SimpleGraph.adjMatrix ℝ G) →
        ∃ C : G.ConnectedComponent, ∃ d : ℕ,
          componentRegular G C d ∧ (d : ℝ) = lambdaMax (SimpleGraph.adjMatrix ℝ G)) ∧
      (lambdaMaxG G α = α * (G.maxDegree : ℝ) +
        (1 - α) * lambdaMax (SimpleGraph.adjMatrix ℝ G) →
        ∃ C : G.ConnectedComponent, componentRegular G C G.maxDegree)

def claim_18 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → (∀ v : V, ∃ w : V, G.Adj v w) →
      lambdaMaxG G α ≤ Finset.univ.sup' Finset.univ_nonempty (merrisRow G α) ∧
      Finset.univ.inf' Finset.univ_nonempty (merrisRow G α) ≤ lambdaMaxG G α ∧
      (1 / 2 < α → α < 1 → G.Connected →
        (lambdaMaxG G α = Finset.univ.sup' Finset.univ_nonempty (merrisRow G α) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d) ∧
        (lambdaMaxG G α = Finset.univ.inf' Finset.univ_nonempty (merrisRow G α) ↔
          ∃ d : ℕ, G.IsRegularOfDegree d))

def claim_19 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ hE : (edgePairs G).Nonempty,
      lambdaMaxG G α ≤ (edgePairs G).sup' hE (fun p => edgeTerm G α p.1 p.2) ∧
      (edgePairs G).inf' hE (fun p => edgeTerm G α p.1 p.2) ≤ lambdaMaxG G α

def claim_20 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V) (instN : Nonempty V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : Nonempty V := instN
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      lambdaMaxG G α ^ 2 ≤ Finset.univ.sup' Finset.univ_nonempty (secondBoundTerm G α) ∧
      Finset.univ.inf' Finset.univ_nonempty (secondBoundTerm G α) ≤ lambdaMaxG G α ^ 2

end Audit.A5417
