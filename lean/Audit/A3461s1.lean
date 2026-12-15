import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s1

noncomputable def dominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ ∀ v : V, v ∉ S → ∃ w ∈ S, G.Adj v w}

noncomputable def totalDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ ∀ v : V, ∃ w ∈ S, G.Adj v w}

def claim_1 : Prop :=
  ∀ k : ℤ, 1 ≤ k →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected ∧
      ((totalDominationNumber (G.boxProd (⊤ : SimpleGraph (Fin 2))) : ℤ)
        - 2 * (dominationNumber G : ℤ) = k)

end Audit.A3461s1
