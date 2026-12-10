import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1727

open scoped BigOperators

def simpleAdj {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u)

def cliqueVertices {n : Nat} (adj : Fin n → Fin n → Bool) (vertices : Finset (Fin n)) : Prop :=
  ∀ u ∈ vertices, ∀ v ∈ vertices, u ≠ v → adj u v = true

def cliqueOrder {n : Nat} (adj : Fin n → Fin n → Bool) (size : Nat) : Prop :=
  (∃ vertices, cliqueVertices adj vertices ∧ vertices.card = size) ∧
  (∀ vertices, cliqueVertices adj vertices → vertices.card ≤ size)

def localCliqueOrder {n : Nat} (adj : Fin n → Fin n → Bool)
    (size : Fin n → Fin n → Nat) : Prop :=
  ∀ u v, adj u v = true →
    (∃ vertices, cliqueVertices adj vertices ∧ u ∈ vertices ∧ v ∈ vertices ∧
      vertices.card = size u v) ∧
    (∀ vertices, cliqueVertices adj vertices → u ∈ vertices → v ∈ vertices →
      vertices.card ≤ size u v)

def simplex {n : Nat} (z : Fin n → ℝ) : Prop :=
  (∀ u, 0 ≤ z u) ∧ (∑ u, z u) = 1

def completeParts {n : Nat} (adj : Fin n → Fin n → Bool)
    (z : Fin n → ℝ) (size : Nat) : Prop :=
  ∃ part : {u : Fin n // z u ≠ 0} → Fin size, Function.Surjective part ∧
    ∀ u v, adj u.val v.val = true ↔ part u ≠ part v

noncomputable def graphForm {n : Nat} (adj : Fin n → Fin n → Bool) (z : Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, z u * (if adj u v then 1 else 0) * z v

noncomputable def weightedGraphForm {n : Nat} (adj : Fin n → Fin n → Bool)
    (size : Fin n → Fin n → Nat) (z : Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, z u * (if adj u v then (size u v : ℝ) / ((size u v : ℝ) - 1) else 0) * z v

def claim_1 : Prop :=
  ∀ n : Nat, ∀ adj : Fin n → Fin n → Bool, ∀ size : Nat, ∀ z : Fin n → ℝ,
    simpleAdj adj → cliqueOrder adj size → simplex z →
    (graphForm adj z = 1 - 1 / (size : ℝ) ↔ completeParts adj z size)

def claim_2 : Prop :=
  ∀ n : Nat, ∀ adj : Fin n → Fin n → Bool, ∀ size : Nat,
    ∀ edgeSize : Fin n → Fin n → Nat, ∀ z : Fin n → ℝ,
    simpleAdj adj → cliqueOrder adj size → 2 ≤ size → localCliqueOrder adj edgeSize → simplex z →
    weightedGraphForm adj edgeSize z ≤ 1 ∧
    (weightedGraphForm adj edgeSize z = 1 ↔ completeParts adj z size)

end Audit.A1727
