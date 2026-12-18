import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Lattice

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4337s1

open scoped Classical

/-- Cartesian product (prism) G □ K_2 on vertex set V × Bool. -/
def prism {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.2 = q.2 ∧ G.Adj p.1 q.1)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2 rfl
    · exact G.ne_of_adj h2 rfl⟩

/-- S is a dominating set of G if every vertex outside S has a neighbor in S. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- S is a total dominating set of G if every vertex has a neighbor in S. -/
def IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj u v

/-- Domination number γ(G): minimum size of a dominating set of G. -/
noncomputable def domNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, IsDominatingSet G S ∧ S.card = k }

/-- Total domination number γ_t(G): minimum size of a total dominating set of G. -/
noncomputable def totalDomNum {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, IsTotalDominatingSet G S ∧ S.card = k }

/-- Theorem 1.2 of arXiv:1606.08143v1 (as printed):
For each integer k ≥ 1, there exists a connected finite graph G_k satisfying
γ_t(G_k □ K_2) - 2 γ(G_k) = k. -/
def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧
      (totalDomNum (prism G) : ℤ) - 2 * (domNum G : ℤ) = (k : ℤ)

end Audit.A4337s1
