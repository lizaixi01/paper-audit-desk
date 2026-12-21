import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9073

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

noncomputable def lambdaKG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (k : Fin (Fintype.card V)) : ℝ :=
  lambdaK (aMatrix G α) (aMatrix_isHermitian G α) k

noncomputable def lambdaMaxG {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  lambdaMax (aMatrix G α)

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

def HasNonnegEigen {V : Type*} [Fintype V] (M : Matrix V V ℝ) (μ : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ (∀ v, 0 ≤ x v) ∧ M.mulVec x = μ • x

def positiveSet {V : Type*} (x : V → ℝ) : Set V := {v | 0 < x v}

noncomputable def subgraphLambdaMax {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) (α : ℝ) : ℝ :=
  letI : Fintype H.verts := Fintype.ofFinite H.verts
  letI : DecidableEq H.verts := Classical.decEq H.verts
  letI : DecidableRel H.coe.Adj := Classical.decRel _
  lambdaMax (aMatrix H.coe α)

def claim_1 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α β : ℝ, 0 ≤ β → β < α → α ≤ 1 →
      ∀ k : Fin (Fintype.card V),
        lambdaKG G β k ≤ lambdaKG G α k ∧
        (G.Connected →
          lambdaKG G β k < lambdaKG G α k ∨
          (k.val = 0 ∧ ∃ d : ℕ, G.IsRegularOfDegree d))

def claim_2 : Prop :=
  ∀ (V : Type*) (instF : Fintype V) (instD : DecidableEq V)
    (G : SimpleGraph V) (instAdj : DecidableRel G.Adj),
    letI : Fintype V := instF
    letI : DecidableEq V := instD
    letI : DecidableRel G.Adj := instAdj
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      (∀ k : Fin (Fintype.card V),
        lambdaKG G α k ≤ (degreeK G k : ℝ)) ∧
      lambdaMaxG G α ≤ (G.maxDegree : ℝ)

def claim_3 : Prop :=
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
          ∀ H : G.Subgraph, H ≠ ⊤ → H.verts.Nonempty →
            subgraphLambdaMax G H α < lambdaMaxG G α)

end Audit.A9073
