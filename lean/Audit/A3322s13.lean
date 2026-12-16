import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s13

def IsEdgeMetricGenerator {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u w u' w' : V, G.Adj u w → G.Adj u' w' →
    ¬ ((u = u' ∧ w = w') ∨ (u = w' ∧ w = u')) →
    ∃ v : V, v ∈ S ∧ min (G.edist v u) (G.edist v w) ≠ min (G.edist v u') (G.edist v w')

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V), G.Connected →
  ∀ (C : Finset ℕ) (comp : ℕ → Fin 10 → V) (j : ℕ), j ∈ C →
  Function.Injective (comp j) →
  (∀ i k : Fin 10, G.Adj (comp j i) (comp j k) ↔
    ((i.val = 0 ∧ k.val = 1) ∨ (i.val = 1 ∧ k.val = 0) ∨
     (i.val = 0 ∧ k.val = 2) ∨ (i.val = 2 ∧ k.val = 0) ∨
     (i.val = 3 ∧ k.val = 1) ∨ (i.val = 1 ∧ k.val = 3) ∨
     (i.val = 3 ∧ k.val = 2) ∨ (i.val = 2 ∧ k.val = 3) ∨
     (i.val = 1 ∧ k.val = 4) ∨ (i.val = 4 ∧ k.val = 1) ∨
     (i.val = 4 ∧ k.val = 5) ∨ (i.val = 5 ∧ k.val = 4) ∨
     (i.val = 4 ∧ k.val = 6) ∨ (i.val = 6 ∧ k.val = 4) ∨
     (i.val = 2 ∧ k.val = 7) ∨ (i.val = 7 ∧ k.val = 2) ∨
     (i.val = 7 ∧ k.val = 8) ∨ (i.val = 8 ∧ k.val = 7) ∨
     (i.val = 7 ∧ k.val = 9) ∨ (i.val = 9 ∧ k.val = 7))) →
  ∀ S : Set V, IsEdgeMetricGenerator G S →
  (comp j 5 ∈ S ∨ comp j 6 ∈ S) ∧ (comp j 8 ∈ S ∨ comp j 9 ∈ S)

end Audit.A3322s13
