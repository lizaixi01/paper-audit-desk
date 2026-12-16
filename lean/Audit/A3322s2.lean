import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s2

def completeBipartiteGraph (r t : Nat) : SimpleGraph (Sum (Fin r) (Fin t)) :=
  SimpleGraph.fromRel (fun a b =>
    match a, b with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True)

noncomputable def edgeDistance {V : Type*} (G : SimpleGraph V) (a b v : V) : Nat :=
  min (G.dist a v) (G.dist b v)

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃a b c d : V⦄,
    G.Adj a b → G.Adj c d → Sym2.mk a b ≠ Sym2.mk c d →
      ∃ w ∈ S, edgeDistance G a b w ≠ edgeDistance G c d w

def IsMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄,
    x ≠ y →
      ∃ w ∈ S, G.dist w x ≠ G.dist w y

noncomputable def edgeMetricDimension {V : Type*} (G : SimpleGraph V) : Nat :=
  sInf {k : Nat |
    ∃ S : Finset V, S.card = k ∧ IsEdgeMetricGenerator G (↑S)}

noncomputable def metricDimension {V : Type*} (G : SimpleGraph V) : Nat :=
  sInf {k : Nat |
    ∃ S : Finset V, S.card = k ∧ IsMetricGenerator G (↑S)}

def claim_1 : Prop :=
  ∀ (r t : Nat),
    0 < r → 0 < t → ¬ (r = 1 ∧ t = 1) →
      edgeMetricDimension (completeBipartiteGraph r t) = r + t - 2 ∧
      metricDimension (completeBipartiteGraph r t) = r + t - 2 ∧
      edgeMetricDimension (completeBipartiteGraph r t) =
        metricDimension (completeBipartiteGraph r t)

end Audit.A3322s2
