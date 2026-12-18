import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4337s23

open scoped Classical

/-- Path graph P_n on n vertices. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- Complete graph K_n on n vertices. -/
def completeGraph (n : ℕ) : SimpleGraph (Fin n) := ⊤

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

/-- A dominating set of a simple graph G. -/
def IsDominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- A total dominating set of a simple graph G. -/
def IsTotalDominating {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj u v

/-- The domination number γ(G) of a finite graph G. -/
noncomputable def domNum {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, IsDominating G S ∧ S.card = k }

/-- The total domination number γ_t(G) of a finite graph G. -/
noncomputable def totalDomNum {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, IsTotalDominating G S ∧ S.card = k }

/-- Section 5, final numerical comparisons (p. 10) of arXiv:1606.08143:
γ(P_3) = 2, γ_t(P_3 □ K_3) = γ_t(P_3 □ P_3) = 4, γ_t(P_3 □ K_4) = 4, γ_t(P_3 □ P_4) = 6. -/
def claim_1 : Prop :=
  domNum (pathGraph 3) = 2 ∧
  totalDomNum (cartProd (pathGraph 3) (completeGraph 3)) = 4 ∧
  totalDomNum (cartProd (pathGraph 3) (pathGraph 3)) = 4 ∧
  totalDomNum (cartProd (pathGraph 3) (completeGraph 4)) = 4 ∧
  totalDomNum (cartProd (pathGraph 3) (pathGraph 4)) = 6

end Audit.A4337s23
