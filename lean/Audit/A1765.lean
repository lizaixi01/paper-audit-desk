import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Audit.A1765

def agreeAfterDeletion {V : Type} [DecidableEq V]
    (G H : SimpleGraph V) (deleted : Finset V) : Prop :=
  ∀ u v, u ∉ deleted → v ∉ deleted → (G.Adj u v ↔ H.Adj u v)

def coversDisagreements {V : Type} [DecidableEq V]
    (G H : SimpleGraph V) (cover : Finset V) : Prop :=
  ∀ u v, ((G.Adj u v ∧ ¬ H.Adj u v) ∨ (H.Adj u v ∧ ¬ G.Adj u v)) →
    u ∈ cover ∨ v ∈ cover

def leastSize {V : Type} (P : Finset V → Prop) (k : ℕ) : Prop :=
  (∃ S, P S ∧ S.card = k) ∧ ∀ T, P T → k ≤ T.card

def claim_1 : Prop :=
  ∀ (n : Nat) (G H : SimpleGraph (Fin n)), ∃ k,
    leastSize (agreeAfterDeletion G H) k ∧ leastSize (coversDisagreements G H) k

end Audit.A1765
