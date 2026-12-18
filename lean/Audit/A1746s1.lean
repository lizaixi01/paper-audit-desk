import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1746s1

def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ v w : V, G.Adj v w → c v ≠ c w

def IsEdge {V : Type} [DecidableEq V] (G : SimpleGraph V) (e : Finset V) : Prop :=
  e.card = 2 ∧ ∀ v ∈ e, ∀ w ∈ e, v ≠ w → G.Adj v w

noncomputable def edgeFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset V) :=
  by
    classical
    exact Finset.univ.filter (fun e : Finset V => IsEdge G e)

def IsMatching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, e ∈ edgeFinset G) ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂

noncomputable def matchingCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℕ :=
  by
    classical
    exact
      (Finset.univ.filter
        (fun M : Finset (Finset V) => IsMatching G M ∧ M.card = k)).card

noncomputable def adjMatrix {V : Type} [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℤ :=
  by
    classical
    exact fun i j => if G.Adj i j then 1 else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V),
    Fintype.card V = n →
    IsBipartite G →
      Matrix.charpoly (adjMatrix G) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℤ) ^ k) *
            Polynomial.C ((matchingCount G k : ℤ)) *
              Polynomial.X ^ (n - 2 * k)

end Audit.A1746s1
