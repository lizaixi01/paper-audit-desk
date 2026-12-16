import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s57

open scoped BigOperators

noncomputable def coordSupport {Fq : Type*} [Field Fq] {n k : ℕ}
    (c : Fin n → Fin k → Fq) (i : Fin n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun j => c i j ≠ 0)

noncomputable def pointRank {Fq : Type*} [Field Fq] {n k : ℕ}
    (c : Fin n → Fin k → Fq) (S : Finset (Fin n)) : ℕ :=
  Module.finrank Fq (Submodule.span Fq {v | ∃ i ∈ S, v = c i})

noncomputable def InformationLocality {Fq : Type*} [Field Fq] {n k r : ℕ}
    (c : Fin n → Fin k → Fq) : Prop := by
  classical
  exact ∃ I : Finset (Fin n),
    pointRank c I = k ∧
    ∀ i ∈ I, ∃ (R : Finset (Fin n)) (a : Fin n → Fq),
      R.card ≤ r ∧ c i = ∑ j ∈ R, a j • c j

noncomputable def Distance {Fq : Type*} [Field Fq] {n k d : ℕ}
    (c : Fin n → Fin k → Fq) : Prop :=
  pointRank c Finset.univ = k ∧
  ∀ S : Finset (Fin n), pointRank c S ≤ k - 1 → S.card ≤ n - d

noncomputable def Systematic {Fq : Type*} [Field Fq] {n k : ℕ}
    (c : Fin n → Fin k → Fq) : Prop :=
  ∃ p : Fin k ↪ Fin n,
    ∀ i j : Fin k, c (p i) j = if j = i then 1 else 0

noncomputable def Canonical {Fq : Type*} [Field Fq] {n k r d : ℕ}
    (c : Fin n → Fin k → Fq) : Prop := by
  classical
  exact ∃ (I Cp Cpp : Finset (Fin n))
    (pI : Fin k ↪ I) (pCp : Fin (k / r) ↪ Cp)
    (pCpp : Fin (d - 2) ↪ Cpp),
    I ∪ Cp ∪ Cpp = Finset.univ ∧
    Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
    (∀ i j : Fin k, c (pI i) j = if j = i then 1 else 0) ∧
    (∀ a : Fin (k / r), (coordSupport c (pCp a)).card = r) ∧
    (∀ a b : Fin (k / r), a ≠ b →
      Disjoint (coordSupport c (pCp a)) (coordSupport c (pCp b))) ∧
    (Finset.univ.biUnion (fun a => coordSupport c (pCp a)) = Finset.univ) ∧
    (∀ a : Fin (d - 2), (coordSupport c (pCpp a)).card = k)

noncomputable def StrongCanonicalStatement {Fq : Type*} [Field Fq] {n k r d : ℕ}
    (c : Fin n → Fin k → Fq) : Prop :=
  Systematic c → InformationLocality (r := r) c → Distance (d := d) c →
    Canonical (r := r) (d := d) c

def claim_1 : Prop :=
  ∀ (k r d n q : ℕ),
    r < k → r ∣ k → n = k + k / r + d - 2 →
    (∀ (Fq : Type*) [Field Fq] [Fintype Fq],
      Nat.card Fq = q → d < r + 3 →
      ∀ c : Fin n → Fin k → Fq, StrongCanonicalStatement (r := r) (d := d) c) →
    r < d + 3

end Audit.A3748s57
