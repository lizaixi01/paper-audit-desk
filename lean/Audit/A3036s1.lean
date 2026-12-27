import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s1

structure PaperGraph where
  V : Type
  fintype : Fintype V
  decEq : DecidableEq V
  graph : SimpleGraph V

noncomputable def triangulate (X : PaperGraph) : PaperGraph where
  V := X.V ⊕ {e : Sym2 X.V // e ∈ X.graph.edgeSet}
  fintype :=
    letI : Fintype X.V := X.fintype
    letI : DecidableEq X.V := X.decEq
    letI : DecidablePred (fun e : Sym2 X.V => e ∈ X.graph.edgeSet) :=
      fun e => Classical.propDecidable (e ∈ X.graph.edgeSet)
    inferInstance
  decEq := Classical.decEq (X.V ⊕ {e : Sym2 X.V // e ∈ X.graph.edgeSet})
  graph :=
    SimpleGraph.fromRel (fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => X.graph.Adj u v
      | Sum.inl u, Sum.inr e => u ∈ e.1
      | _, _ => False)

noncomputable def triangulateIter (X : PaperGraph) : Nat → PaperGraph
  | 0 => X
  | n + 1 => triangulate (triangulateIter X n)

def vertexCount (X : PaperGraph) : Nat :=
  @Fintype.card X.V X.fintype

noncomputable def adjValue (X : PaperGraph) (i j : X.V) : ℝ :=
  @ite ℝ (X.graph.Adj i j) (Classical.propDecidable (X.graph.Adj i j)) (1 : ℝ) 0

noncomputable def graphDegree (X : PaperGraph) (i : X.V) : ℝ :=
  letI : Fintype X.V := X.fintype
  Finset.univ.sum (fun j : X.V => adjValue X i j)

noncomputable def normalizedLaplacian (X : PaperGraph) : Matrix X.V X.V ℝ :=
  fun i j =>
    @ite ℝ (i = j) (X.decEq i j) (1 : ℝ) 0 -
      adjValue X i j / Real.sqrt (graphDegree X i * graphDegree X j)

noncomputable def graphEigenvalue (X : PaperGraph) (lam : ℝ) : Prop :=
  letI : Fintype X.V := X.fintype
  letI : DecidableEq X.V := X.decEq
  (Matrix.charpoly (normalizedLaplacian X)).eval lam = 0

noncomputable def graphEigenMultiplicity (X : PaperGraph) (lam : ℝ) : Nat :=
  letI : Fintype X.V := X.fintype
  letI : DecidableEq X.V := X.decEq
  Polynomial.rootMultiplicity lam (Matrix.charpoly (normalizedLaplacian X))

def claim_1 : Prop :=
  ∀ (X : PaperGraph), X.graph.Connected →
    (∀ v : X.V, 0 < graphDegree X v) →
      ∀ (n : Nat), 0 < n →
        (∀ (lam : ℝ),
          graphEigenvalue (triangulateIter X n) lam →
          lam ≠ 1 → lam ≠ (3 : ℝ) / 2 →
            graphEigenvalue (triangulateIter X (n - 1)) ((2 : ℝ) * lam) ∧
            graphEigenMultiplicity (triangulateIter X (n - 1)) ((2 : ℝ) * lam) =
              graphEigenMultiplicity (triangulateIter X n) lam) ∧
        graphEigenMultiplicity (triangulateIter X n) ((3 : ℝ) / 2) =
          vertexCount (triangulateIter X (n - 1))

end Audit.A3036s1
