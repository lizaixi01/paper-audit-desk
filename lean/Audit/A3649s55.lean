import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s55

open Finset Matrix SimpleGraph

def joinedPages (joined : Bool) (t : ℕ) : SimpleGraph (Bool ⊕ Fin t) where
  Adj u v := match u, v with
    | .inl i, .inl j => joined = true ∧ i ≠ j
    | .inr _, .inr _ => False
    | _, _ => True
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact ⟨h.1,Ne.symm h.2⟩
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro v
    cases v with
    | inl i => exact fun h => h.2 rfl
    | inr i => exact id

noncomputable def crossEdges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  ∑ v ∈ B, ∑ u ∈ A, if G.Adj u v then 1 else 0

def outside {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : Finset V :=
  univ \ insert u (G.neighborFinset u)

noncomputable def topEigenvalue {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  univ.sup' univ_nonempty (G.isHermitian_adjMatrix ℝ).eigenvalues

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ), k ≤ l → G.Connected →
    ¬ (joinedPages true (k + 1)).IsContained G →
    ¬ (joinedPages false (l + 1)).IsContained G →
    let n : ℝ := Fintype.card V
    let a := (k : ℝ) + 1 - l
    let b := (n - 1) * l
    let r := (a + Real.sqrt (a ^ 2 + 4 * b)) / 2
    topEigenvalue G = r → r < (G.maxDegree : ℝ) →
    ∀ u : V,
      let A := G.neighborFinset u
      let B := outside G u
      let e := crossEdges G A B
      (∑ v ∈ A, ((G.degree v : ℝ) - k - 1)) = e ∧
      (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ)) = e ∧
      (∑ v ∈ A, ((G.neighborFinset v ∩ A).card : ℝ)) = e ∧
      e = (n - (G.degree u : ℝ) - 1) * l

end Audit.A3649s55
