import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s1

def IsDistanceRegularGraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (b c : ℕ → ℕ) : Prop :=
  G.Connected ∧
  (∀ u v : V, G.dist u v ≤ d) ∧
  (∃ u v : V, G.dist u v = d) ∧
  (∀ (i : ℕ), i ≤ d → ∀ u v : V, G.dist u v = i →
    (G.neighborFinset v |>.filter (fun w => G.dist u w = i - 1)).card = c i ∧
    (G.neighborFinset v |>.filter (fun w => G.dist u w = i + 1)).card = b i)

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (b c : ℕ → ℕ),
    IsDistanceRegularGraph G d b c →
    1 ≤ d →
    (1 < d → b 0 > b 1) ∧
    (∀ i : ℕ, i + 1 ≤ d → b i ≥ b (i + 1)) ∧
    0 < b (d - 1) ∧
    c 1 = 1 ∧
    (∀ i : ℕ, i + 1 ≤ d → c i ≤ c (i + 1)) ∧
    c d ≤ b 0

end Audit.A3528s1
