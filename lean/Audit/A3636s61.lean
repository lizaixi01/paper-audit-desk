import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s61

universe u

abbrev GraphEdge {V : Type u} [DecidableEq V] (G : SimpleGraph V) :=
  {s : Finset V // s.card = 2 ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v}

noncomputable def nonnegativeIncidence {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} : V → GraphEdge G → ℤ :=
  fun v e => if v ∈ e.val then (1 : ℤ) else 0

def IsSignedIncidence {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    (σ : GraphEdge G → ℤ) (η : V → GraphEdge G → ℤ) : Prop :=
  (∀ (v : V) (e : GraphEdge G), η v e = 0 ↔ v ∉ e.val) ∧
  (∀ (v : V) (e : GraphEdge G),
    v ∈ e.val → η v e = (1 : ℤ) ∨ η v e = -1) ∧
  (∀ (e : GraphEdge G) (u v : V),
    u ∈ e.val → v ∈ e.val → u ≠ v → η u e * η v e = -(σ e))

noncomputable def unsignedLineAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix (GraphEdge G) (GraphEdge G) ℤ :=
  fun e f =>
    if e.val = f.val then (0 : ℤ)
    else (Finset.univ : Finset V).sum (fun v : V =>
      if v ∈ e.val ∧ v ∈ f.val then (1 : ℤ) else 0)

noncomputable def negativeUnsignedLineAdj {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix (GraphEdge G) (GraphEdge G) ℤ :=
  fun e f => -(unsignedLineAdj G e f)

noncomputable def lineAdjFromIncidence {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (η : V → GraphEdge G → ℤ) :
    Matrix (GraphEdge G) (GraphEdge G) ℤ :=
  fun e f =>
    (if e.val = f.val then (2 : ℤ) else 0) -
      (Finset.univ : Finset V).sum (fun v : V => η v e * η v f)

noncomputable def graphVertexDegree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ :=
  letI : DecidablePred (fun w : V => G.Adj v w) :=
    fun w => Classical.propDecidable (G.Adj v w)
  ((Finset.univ : Finset V).filter (fun w => G.Adj v w)).card

noncomputable def lineDegree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : GraphEdge G) : ℕ :=
  (Finset.univ : Finset V).sum (fun v : V =>
    if v ∈ e.val then graphVertexDegree G v - 1 else 0)

noncomputable def lineLaplacian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Matrix (GraphEdge G) (GraphEdge G) ℤ) :
    Matrix (GraphEdge G) (GraphEdge G) ℤ :=
  fun e f =>
    (if e.val = f.val then (lineDegree G e : ℤ) else 0) - A e f

noncomputable def signlessUnsignedLineLaplacian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix (GraphEdge G) (GraphEdge G) ℤ :=
  fun e f =>
    (if e.val = f.val then (lineDegree G e : ℤ) else 0) +
      unsignedLineAdj G e f

def isBipartiteGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ u v : V, G.Adj u v → color u ≠ color v

noncomputable def maxDegreeAtMostTwo {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∀ v : V, graphVertexDegree G v ≤ 2

def claim_1 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (lineAdjFromIncidence (V := V) (G := G)
        (nonnegativeIncidence (V := V) (G := G)) =
      negativeUnsignedLineAdj G) ∧
    ((∃ η : V → GraphEdge G → ℤ,
        IsSignedIncidence (V := V) (G := G)
          (fun _ : GraphEdge G => (1 : ℤ)) η ∧
        lineAdjFromIncidence (V := V) (G := G) η = unsignedLineAdj G) →
      (isBipartiteGraph G ∧ maxDegreeAtMostTwo G)) ∧
    (lineLaplacian G
        (lineAdjFromIncidence (V := V) (G := G)
          (nonnegativeIncidence (V := V) (G := G))) =
      signlessUnsignedLineLaplacian G)

end Audit.A3636s61
