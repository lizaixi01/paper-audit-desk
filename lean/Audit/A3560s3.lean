import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3560s3

def Delta_v {V : Type*} [Fintype V] (adj : V → V → ℕ)
    (f : V → ℤ) (v : V) : ℤ :=
  ∑ w : V, (adj v w : ℤ) * (f v - f w)

def IsConnected {V : Type*} [Fintype V] (adj : V → V → ℕ) : Prop :=
  (SimpleGraph.fromRel (fun u v => adj u v > 0)).Connected

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] (adj : V → V → ℕ),
    (∀ u v, adj u v = adj v u) →
    (∀ v, adj v v = 0) →
    IsConnected adj →
    ∀ f : V → ℤ,
      (∃ u v, f u ≠ f v) →
      (∃ v, (∀ w, f w ≤ f v) ∧ Delta_v adj f v > 0) ∧
      (∃ v, (∀ w, f v ≤ f w) ∧ Delta_v adj f v < 0)

end Audit.A3560s3
