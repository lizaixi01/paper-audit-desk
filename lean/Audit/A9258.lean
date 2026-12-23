import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9258

structure AuditHypergraph where
  vertexCount : ℕ
  edgeCount : ℕ
  incidence : Fin vertexCount → Fin edgeCount → Bool
  vertex_covered : ∀ i, ∃ j, incidence i j = true
  edge_nonempty : ∀ j, ∃ i, incidence i j = true
  edge_distinct : ∀ j₁ j₂, (∀ i, incidence i j₁ = incidence i j₂) → j₁ = j₂

def boolNat (b : Bool) : ℕ := if b then 1 else 0

def isMatchingSubset (H : AuditHypergraph) (S : Finset (Fin H.edgeCount)) : Prop :=
  ∀ i, (S.filter (fun j => H.incidence i j)).card ≤ 1

def isTransversalSubset (H : AuditHypergraph) (T : Finset (Fin H.vertexCount)) : Prop :=
  ∀ j, ∃ i ∈ T, H.incidence i j = true

noncomputable def matchingNumber (H : AuditHypergraph) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun S : Finset (Fin H.edgeCount) => isMatchingSubset H S)).image Finset.card).sup id

noncomputable def transversalNumber (H : AuditHypergraph) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset (Fin H.vertexCount), isTransversalSubset H T ∧ k = T.card}

def matchingFeasible (H : AuditHypergraph) (z : Fin H.edgeCount → Bool) : Prop :=
  ∀ i, ∑ j : Fin H.edgeCount, boolNat (H.incidence i j) * boolNat (z j) ≤ 1

def transversalFeasible (H : AuditHypergraph) (w : Fin H.vertexCount → Bool) : Prop :=
  ∀ j, 1 ≤ ∑ i : Fin H.vertexCount, boolNat (H.incidence i j) * boolNat (w i)

noncomputable def matchingILPValue (H : AuditHypergraph) : ℕ :=
  sSup {k : ℕ | ∃ z : Fin H.edgeCount → Bool, matchingFeasible H z ∧
    k = ∑ j : Fin H.edgeCount, boolNat (z j)}

noncomputable def transversalILPValue (H : AuditHypergraph) : ℕ :=
  sInf {k : ℕ | ∃ w : Fin H.vertexCount → Bool, transversalFeasible H w ∧
    k = ∑ i : Fin H.vertexCount, boolNat (w i)}

def claim_1 : Prop := ∀ H : AuditHypergraph,
  matchingNumber H = matchingILPValue H ∧ transversalNumber H = transversalILPValue H

end Audit.A9258
