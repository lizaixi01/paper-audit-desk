import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7519

open scoped Classical BigOperators

noncomputable def IsPartition {n : ℕ} (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  P.biUnion id = Finset.univ

noncomputable def prel {n : ℕ} (P : Finset (Finset (Fin n))) (i j : Fin n) : Prop :=
  ∃ B ∈ P, i ∈ B ∧ j ∈ B

noncomputable def minSet {n : ℕ} (P : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ B ∈ P, i ∈ B ∧ ∀ j ∈ B, i ≤ j)

noncomputable def maxSet {n : ℕ} (P : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ B ∈ P, i ∈ B ∧ ∀ j ∈ B, j ≤ i)

noncomputable def arcs {n : ℕ} (P : Finset (Finset (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ prel P p.1 p.2 ∧
      ∀ k : Fin n, p.1 < k → k < p.2 → ¬ prel P p.1 k)

noncomputable def HasCrossing {n : ℕ} (P : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ i j : Fin k → Fin n,
    (∀ t, (i t, j t) ∈ arcs P) ∧ StrictMono i ∧ StrictMono j ∧ (∀ a b, i a < j b)

noncomputable def HasNesting {n : ℕ} (P : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ i j : Fin k → Fin n,
    (∀ t, (i t, j t) ∈ arcs P) ∧ StrictMono i ∧ StrictAnti j ∧ (∀ a b, i a < j b)

noncomputable def cr {n : ℕ} (P : Finset (Finset (Fin n))) : ℕ :=
  sSup {k : ℕ | HasCrossing P k}

noncomputable def ne {n : ℕ} (P : Finset (Finset (Fin n))) : ℕ :=
  sSup {k : ℕ | HasNesting P k}

def claim_1 : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin n)), S.card = T.card →
    ∀ i j : ℕ,
      (Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
        IsPartition P ∧ minSet P = S ∧ maxSet P = T ∧ cr P = i ∧ ne P = j)).card =
      (Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
        IsPartition P ∧ minSet P = S ∧ maxSet P = T ∧ cr P = j ∧ ne P = i)).card

def claim_2 : Prop :=
  ∀ (n k l : ℕ),
    (Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
        IsPartition P ∧ cr P < k ∧ ne P < l)).card =
    (Finset.univ.filter (fun P : Finset (Finset (Fin n)) =>
        IsPartition P ∧ cr P < l ∧ ne P < k)).card

def claim_3 : Prop :=
  ∀ (n k : ℕ),
    (Finset.univ.filter (fun P : Finset (Finset (Fin n)) => IsPartition P ∧ cr P < k)).card =
    (Finset.univ.filter (fun P : Finset (Finset (Fin n)) => IsPartition P ∧ ne P < k)).card

end Audit.A7519
