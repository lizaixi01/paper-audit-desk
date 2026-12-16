import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s16

def EdgeMetricGenerator {V : Type} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u w u' w' : V, G.Adj u w → G.Adj u' w' →
    ¬ ((u = u' ∧ w = w') ∨ (u = w' ∧ w = u')) →
    ∃ s ∈ S, min (G.dist s u) (G.dist s w) ≠ min (G.dist s u') (G.dist s w')

noncomputable def edgeMetricDimension {V : Type} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ EdgeMetricGenerator G S}

def Satisfiable {n m : ℕ} (clause : Fin m → Fin 3 → Fin n × Bool) : Prop :=
  ∃ a : Fin n → Bool, ∀ j : Fin m, ∃ s : Fin 3, a (clause j s).1 = (clause j s).2

def adjBase {n m : ℕ} (clause : Fin m → Fin 3 → Fin n × Bool)
    (u v : (Fin n × Fin 6) ⊕ (Fin m × Fin 10)) : Prop :=
  (∃ i : Fin n, ∃ k l : Fin 6,
    u = Sum.inl (i, k) ∧ v = Sum.inl (i, l) ∧
    ((k = 0 ∧ l = 2) ∨ (k = 0 ∧ l = 3) ∨ (k = 4 ∧ l = 2) ∨
     (k = 5 ∧ l = 3) ∨ (k = 1 ∧ l = 4) ∨ (k = 1 ∧ l = 5))) ∨
  (∃ j : Fin m, ∃ k l : Fin 10,
    u = Sum.inr (j, k) ∧ v = Sum.inr (j, l) ∧
    ((k = 0 ∧ l = 1) ∨ (k = 0 ∧ l = 2) ∨ (k = 3 ∧ l = 1) ∨
     (k = 3 ∧ l = 2) ∨ (k = 1 ∧ l = 4) ∨ (k = 4 ∧ l = 5) ∨
     (k = 4 ∧ l = 6) ∨ (k = 2 ∧ l = 7) ∨ (k = 7 ∧ l = 8) ∨
     (k = 7 ∧ l = 9))) ∨
  (∃ j : Fin m, ∃ s : Fin 3,
    (u = Sum.inl ((clause j s).1, 0) ∧ v = Sum.inr (j, 0) ∧ (clause j s).2 = true) ∨
    (u = Sum.inl ((clause j s).1, 1) ∧ v = Sum.inr (j, 1) ∧ (clause j s).2 = true) ∨
    (u = Sum.inl ((clause j s).1, 0) ∧ v = Sum.inr (j, 1) ∧ (clause j s).2 = false) ∨
    (u = Sum.inl ((clause j s).1, 1) ∧ v = Sum.inr (j, 0) ∧ (clause j s).2 = false)) ∨
  (∃ j : Fin m, ∃ i : Fin n,
    u = Sum.inl (i, 0) ∧ v = Sum.inr (j, 1) ∧
    ∀ s : Fin 3, (clause j s).1 ≠ i) ∨
  (∃ j k : Fin m, j ≠ k ∧ u = Sum.inr (j, 1) ∧ v = Sum.inr (k, 1))

def constructedGraph {n m : ℕ} (clause : Fin m → Fin 3 → Fin n × Bool) :
    SimpleGraph ((Fin n × Fin 6) ⊕ (Fin m × Fin 10)) :=
  SimpleGraph.fromRel (adjBase clause)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (clause : Fin m → Fin 3 → Fin n × Bool),
    (constructedGraph clause).Connected →
    edgeMetricDimension (constructedGraph clause) = 2 * m + n →
    Satisfiable clause

end Audit.A3322s16
