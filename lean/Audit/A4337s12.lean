import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4337s12

open scoped Classical

/-- Cartesian product of two simple graphs G □ H. -/
def cartProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, H.symm.symm _ _ h2⟩
    · exact Or.inr ⟨h1.symm, G.symm.symm _ _ h2⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact H.loopless.irrefl p.2 h2
    · exact G.loopless.irrefl p.1 h2⟩

/-- A total dominating set of a simple graph G. -/
def IsTotalDominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj u v

/-- The total domination number γ_t(G) of a finite graph G. -/
noncomputable def totalDomNum {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, IsTotalDominating G S ∧ S.card = k }

/-- A transversal of the hypergraph component H_X of the open neighborhood hypergraph of
the prism G □ K_2, where X = {(v, b) | color v = b} and Y = {(v, b) | color v ≠ b}. -/
def IsHXTransversal {V : Type} (G : SimpleGraph V) (color : V → Bool)
    (T : Finset (V × Bool)) : Prop :=
  (∀ u ∈ T, color u.1 = u.2) ∧
  (∀ w : V × Bool, color w.1 ≠ w.2 → ∃ u ∈ T, (cartProd G (⊤ : SimpleGraph Bool)).Adj w u)

/-- Transversal number τ(H_X) of the component H_X. -/
noncomputable def tauHX {V : Type} [Fintype V] (G : SimpleGraph V) (color : V → Bool) : ℕ :=
  sInf { k : ℕ | ∃ T : Finset (V × Bool), IsHXTransversal G color T ∧ T.card = k }

/-- Claim 3.2 of arXiv:1606.08143:
For a connected bipartite graph G of order at least 2, γ_t(G □ K_2) = 2 τ(H_X). -/
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (color : V → Bool),
    2 ≤ Fintype.card V →
    G.Connected →
    (∀ u v : V, G.Adj u v → color u ≠ color v) →
    totalDomNum (cartProd G (⊤ : SimpleGraph Bool)) = 2 * tauHX G color

end Audit.A4337s12
