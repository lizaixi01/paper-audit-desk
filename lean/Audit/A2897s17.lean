import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2897s17

noncomputable def predecessors {V : Type*} [Fintype V]
    (M : Set (Sym2 V)) (colour : Sym2 V → ℕ)
    (G : ℕ → V → V → Prop) (x : V) : Set V :=
  {a | ∃ z, s(a, z) ∈ M ∧ x ≠ z ∧ G (colour s(a, z)) a x}

noncomputable def indegree {V : Type*} [Fintype V]
    (M : Set (Sym2 V)) (colour : Sym2 V → ℕ)
    (G : ℕ → V → V → Prop) (x : V) : ℕ :=
  Nat.card (predecessors M colour G x)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V]
    (M M'' : Set (Sym2 V))
    (colour colour'' : Sym2 V → ℕ)
    (G : ℕ → V → V → Prop)
    (x y z z' u u' v : V),
    s(x, y) ∈ M →
    colour s(x, y) = 2 →
    s(u, y) ∈ M'' →
    colour s(u, y) = 2 →
    s(v, z) ∈ M'' →
    colour s(v, z) = 1 →
    y ∈ predecessors M'' colour'' G x →
    y ∉ predecessors M colour G x →
    predecessors M colour G x ⊆
      predecessors M'' colour'' G x ∪ {u, u'} →
    indegree M'' colour'' G x ≥ indegree M colour G x - 1

end Audit.A2897s17
