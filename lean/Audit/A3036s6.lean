import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s6

structure PaperFinGraph where
  vertex : Type
  fintype : Fintype vertex
  graph : SimpleGraph vertex

abbrev paperTriVertex (H : PaperFinGraph) : Type :=
  H.vertex ⊕ { e : Sym2 H.vertex // e ∈ H.graph.edgeSet }

def paperTriRel (H : PaperFinGraph) :
    paperTriVertex H → paperTriVertex H → Prop
  | Sum.inl v, Sum.inl w => H.graph.Adj v w
  | Sum.inl v, Sum.inr e => v ∈ e.1
  | _, _ => False

def paperTriGraph (H : PaperFinGraph) :
    SimpleGraph (paperTriVertex H) :=
  SimpleGraph.fromRel (paperTriRel H)

noncomputable def paperTriFinGraph (H : PaperFinGraph) :
    PaperFinGraph :=
  letI : Fintype H.vertex := H.fintype
  { vertex := paperTriVertex H
    fintype := by
      classical
      infer_instance
    graph := paperTriGraph H }

noncomputable def paperIterFinGraph (H : PaperFinGraph) :
    Nat → PaperFinGraph :=
  fun n =>
    Nat.rec (motive := fun _ => PaperFinGraph) H
      (fun _ prev => paperTriFinGraph prev) n

def paperBaseGraph (V : Type) [Fintype V]
    (G : SimpleGraph V) : PaperFinGraph :=
  { vertex := V
    fintype := inferInstance
    graph := G }

noncomputable def paperVertexCount (H : PaperFinGraph) : Nat :=
  letI : Fintype H.vertex := H.fintype
  Fintype.card H.vertex

noncomputable def paperEdgeCount (H : PaperFinGraph) : Nat :=
  letI : Fintype H.vertex := H.fintype
  by
    classical
    exact H.graph.edgeFinset.card

noncomputable def paperSpanningTreeCount (H : PaperFinGraph) : Nat :=
  letI : Fintype H.vertex := H.fintype
  by
    classical
    exact Fintype.card { T : Finset (Sym2 H.vertex) //
      (∀ e : Sym2 H.vertex, e ∈ T → e ∈ H.graph.edgeSet) ∧
      (SimpleGraph.fromEdgeSet
        { e : Sym2 H.vertex | e ∈ T }).Connected ∧
      T.card + 1 = Fintype.card H.vertex }

def paperSumFirst (f : Nat → Nat) (n : Nat) : Nat :=
  (Finset.range n).sum f

def paperIntPow (a : Nat) (e : Int) : ℚ :=
  if 0 ≤ e then
    (a : ℚ) ^ e.toNat
  else
    (1 : ℚ) / (a : ℚ) ^ (-e).toNat

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected →
    ∀ n : Nat, 0 < n →
      let n0 : Nat := Fintype.card V
      let base : PaperFinGraph := paperBaseGraph V G
      let e0 : Nat := paperEdgeCount base
      let ncount : Nat → Nat :=
        fun k => paperVertexCount (paperIterFinGraph base k)
      let kap : Nat := paperSumFirst ncount n
      let stcount : Nat → Nat :=
        fun k => paperSpanningTreeCount (paperIterFinGraph base k)
      (stcount n : ℚ) =
          paperIntPow 3 ((kap : Int) - (n : Int)) *
          paperIntPow 2
            ((kap : Int) - (n : Int) *
              ((2 : Int) * (n0 : Int) - (e0 : Int) - 1)) *
          (stcount 0 : ℚ) ∧
      (kap : ℚ) =
          (((3 : ℚ) ^ n - 1) / 4) * (e0 : ℚ) +
          (n : ℚ) * ((n0 : ℚ) - (e0 : ℚ) / 2)

end Audit.A3036s6
