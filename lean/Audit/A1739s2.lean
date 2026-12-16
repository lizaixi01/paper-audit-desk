import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1739s2

/-- Adjacency via a set of edges of a multigraph with endpoint function. -/
def Adj {V E : Type} (ends : E → V × V) (F : Set E) (a b : V) : Prop :=
  ∃ e, e ∈ F ∧ (((ends e).1 = a ∧ (ends e).2 = b) ∨
                 ((ends e).1 = b ∧ (ends e).2 = a))

/-- Reachability through a set of edges. -/
inductive Reach {V E : Type} (ends : E → V × V) (F : Set E) : V → V → Prop where
  | refl (a : V) : Reach ends F a a
  | tail {a b c : V} : Reach ends F a b → Adj ends F b c → Reach ends F a c

/-- A subset of edges forming a spanning tree on the vertex set S. -/
def IsTreeOn {V E : Type} (ends : E → V × V) (S : Set V) (T : Set E) : Prop :=
  (∀ e ∈ T, (ends e).1 ∈ S ∧ (ends e).2 ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, Reach ends T a b) ∧
  T.ncard = S.ncard - 1

/-- Number of spanning trees of the multigraph (S, F). -/
noncomputable def TreeCount {V E : Type} (ends : E → V × V) (S : Set V) (F : Set E) : ℕ :=
  {T | T ⊆ F ∧ IsTreeOn ends S T}.ncard

/-- Edges with both endpoints in S (edges of the induced subgraph). -/
def IndEdges {V E : Type} (ends : E → V × V) (S : Set V) : Set E :=
  {e | (ends e).1 ∈ S ∧ (ends e).2 ∈ S}

/-- The rim vertex of W'_5 indexed by i. -/
def rim (i : Fin 5) : Fin 6 := ⟨i + 1, by omega⟩

/-- Endpoint function of W'_5 : vertex 0 is the center u, rim vertices
1,...,5 form a 5-cycle with single edges, and every spoke from u to a
rim vertex is doubled (a new edge parallel to each edge incident with
the central vertex of W_5 was added). -/
def endsW : (Fin 5 ⊕ (Fin 5 × Bool)) → Fin 6 × Fin 6
  | Sum.inl i => (rim i, rim (i + 1))
  | Sum.inr (i, _) => (0, rim i)

/-- C_4(u) for W'_5 with u = 0 : connected induced subgraphs G[S]
with u ∈ S, |S| = 4, such that G - S has no isolated vertices. -/
def C4 : Set (Set (Fin 6)) :=
  {S | (0 : Fin 6) ∈ S ∧ S.ncard = 4 ∧
    (∀ a ∈ S, ∀ b ∈ S, Reach endsW (IndEdges endsW S) a b) ∧
    (∀ v, v ∉ S → ∃ e, (endsW e).1 ∉ S ∧ (endsW e).2 ∉ S ∧
      (v = (endsW e).1 ∨ v = (endsW e).2))}

def claim_1 : Prop :=
  ∀ S ∈ C4, TreeCount endsW S (IndEdges endsW S) = 32

end Audit.A1739s2
