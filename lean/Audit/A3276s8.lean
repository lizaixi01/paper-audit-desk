import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3276s8

open scoped Classical

noncomputable def degree {V : Type} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun v => G.Adj u v).card

def outsideClosed {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (u : V) : Prop :=
  u ∉ S ∧ ∀ v ∈ S, ¬ G.Adj u v

def isolates {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u v, outsideClosed G S u → outsideClosed G S v → ¬ G.Adj u v

noncomputable def isolationNumber {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, S.card = k ∧ isolates G S }

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (δ : ℕ),
    (∀ v, δ ≤ degree G v) → (∃ v, degree G v = δ) → δ ≤ 1 →
    isolationNumber Gᶜ = 1

end Audit.A3276s8
