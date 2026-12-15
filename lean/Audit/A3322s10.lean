import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s10

def IsMetricGenerator {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ s ∈ S, G.dist s x ≠ G.dist s y

def IsEdgeMetricGenerator {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj c d →
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
    ∃ s ∈ S, min (G.dist s a) (G.dist s b) ≠ min (G.dist s c) (G.dist s d)

noncomputable def metricDimension {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsMetricGenerator G S ∧ S.card = k}

noncomputable def edgeMetricDimension {V : Type*} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, IsEdgeMetricGenerator G S ∧ S.card = k}

def IsWheelGraph16 (G : SimpleGraph (Fin 7)) : Prop :=
  ∀ u v : Fin 7, G.Adj u v ↔
    (u = 0 ∧ v ≠ 0) ∨
    (v = 0 ∧ u ≠ 0) ∨
    (u ≠ 0 ∧ v ≠ 0 ∧
      ((u.val % 6 + 1) % 6 = v.val % 6 ∨ (v.val % 6 + 1) % 6 = u.val % 6))

def claim_1 : Prop :=
  ∃ G : SimpleGraph (Fin 7), IsWheelGraph16 G ∧ G.Connected ∧
    edgeMetricDimension G = 5 ∧ metricDimension G = 2 ∧
    edgeMetricDimension G > 2 * metricDimension G

end Audit.A3322s10
