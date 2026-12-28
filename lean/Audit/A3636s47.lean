import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s47

open scoped BigOperators

def IsSign (x : ℤ) : Prop := x = 1 ∨ x = -1

structure SignedGraph (V : Type) where
  graph : SimpleGraph V
  sign : {p : V × V // graph.Adj p.1 p.2} → ℤ

def SignedGraph.IsValid {V : Type} (S : SignedGraph V) : Prop :=
  (∀ (u v : V) (h : S.graph.Adj u v) (h' : S.graph.Adj v u),
    S.sign ⟨(u, v), h⟩ = S.sign ⟨(v, u), h'⟩) ∧
  (∀ q : {e : V × V // S.graph.Adj e.1 e.2}, IsSign (S.sign q))

def SignedGraph.neg {V : Type} (S : SignedGraph V) : SignedGraph V :=
  { graph := S.graph
    sign := fun p => -S.sign p }

structure CycleIn {V : Type} (G : SimpleGraph V) where
  k : ℕ
  c : ℕ → V
  length_ge_three : 3 ≤ k
  closed : c k = c 0
  distinct : ∀ i j : ℕ, i < k → j < k → i ≠ j → c i ≠ c j
  adjacent : ∀ i : ℕ, i < k → G.Adj (c i) (c (i + 1))

def cycleSign {V : Type} (S : SignedGraph V) (C : CycleIn S.graph) : ℤ :=
  ∏ i : Fin C.k, S.sign ⟨(C.c i.val, C.c (i.val + 1)), C.adjacent i.val i.isLt⟩

def Balanced {V : Type} (S : SignedGraph V) : Prop :=
  ∀ C : CycleIn S.graph, cycleSign S C = 1

def IsBipartiteGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ u v : V, G.Adj u v → color u ≠ color v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (S : SignedGraph V),
    SignedGraph.IsValid S →
    ((Balanced S ∧ Balanced (SignedGraph.neg S)) ↔
      (IsBipartiteGraph S.graph ∧ (Balanced S ∨ Balanced (SignedGraph.neg S))))

end Audit.A3636s47
