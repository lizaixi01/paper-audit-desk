import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s2

noncomputable def IsDomSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ w ∈ S, G.Adj v w

noncomputable def IsTotalDomSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

noncomputable def IsPairedDomSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (S : Finset V) : Prop :=
  IsTotalDomSet G S ∧
    ∃ p : V → V, Set.BijOn p (S : Set V) (S : Set V) ∧
      (∀ v ∈ S, p v ∈ S) ∧
      (∀ v ∈ S, p v ≠ v) ∧
      (∀ v ∈ S, p (p v) = v) ∧
      (∀ v ∈ S, G.Adj v (p v))

noncomputable def dominationNumber {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ IsDomSet G S}

noncomputable def totalDominationNumber {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ IsTotalDomSet G S}

noncomputable def pairedDominationNumber {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] : ℕ :=
  sInf {n | ∃ S : Finset V, S.card = n ∧ IsPairedDomSet G S}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v, ∃ w, G.Adj v w) →
      dominationNumber G ≤ totalDominationNumber G ∧
        totalDominationNumber G ≤ pairedDominationNumber G

end Audit.A3461s2
