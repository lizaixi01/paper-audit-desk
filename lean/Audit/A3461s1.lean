import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s1

noncomputable def dominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v}

noncomputable def totalDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ ∀ v : V, ∃ u ∈ S, G.Adj u v}

def prism {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel
    (fun u v : V × Fin 2 => (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = v.2 ∧ G.Adj u.1 v.1))

def claim_1 : Prop :=
  ∀ k : ℤ, 1 ≤ k →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧
      ((totalDominationNumber (prism G) : ℤ) - 2 * (dominationNumber G : ℤ) = k)

end Audit.A3461s1
