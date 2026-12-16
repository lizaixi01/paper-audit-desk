import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3006s12

def hasCycleOfLength (V : Type) (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = m

def claim_1 : Prop :=
  ∀ (k l : ℕ) (V : Type) (G : SimpleGraph V),
    5 ≤ 2 * k + 1 →
    ¬ hasCycleOfLength V G (2 * k + 1) →
    hasCycleOfLength V G l →
    (∀ m : ℕ, hasCycleOfLength V G m → m ≤ l) →
    (∀ m : ℕ, 3 ≤ m → m ≤ l → hasCycleOfLength V G m) →
    l ≤ 2 * k

end Audit.A3006s12
