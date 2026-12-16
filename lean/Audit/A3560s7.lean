import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s7

def lapOp {V : Type} [Fintype V] (adj : V → V → ℕ) (f : V → ℤ) : V → ℤ :=
  fun v => ∑ w, (adj v w : ℤ) * (f v - f w)

def linEquiv {V : Type} [Fintype V] (adj : V → V → ℕ) (D E : V → ℤ) : Prop :=
  ∃ f : V → ℤ, D - E = lapOp adj f

def linSysQ {V : Type} [Fintype V] (adj : V → V → ℕ) (D : V → ℤ) (q : V) :
    Set (V → ℤ) :=
  {E : V → ℤ | linEquiv adj E D ∧ ∀ v : V, v ≠ q → 0 ≤ E v}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (adj : V → V → ℕ),
    (∀ v w : V, adj v w = adj w v) →
    (∀ v : V, adj v v = 0) →
    (∀ v w : V, Relation.ReflTransGen (fun a b : V => 0 < adj a b) v w) →
    ∀ (D : V → ℤ) (q : V), (linSysQ adj D q).Nonempty

end Audit.A3560s7
