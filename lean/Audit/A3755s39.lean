import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s39

open scoped Classical
open Finset

noncomputable def wtVec {k : ℕ} {Fq : Type*} [Field Fq]
    (x : Fin k → Fq) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

noncomputable def locPt {k n : ℕ} {Fq : Type*} [Field Fq]
    (c : Fin n → (Fin k → Fq)) (i : Fin n) : ℕ :=
  sInf {r : ℕ | ∃ (s : Finset (Fin n)) (lam : Fin n → Fq),
    s.card = r ∧ c i = ∑ j ∈ s, lam j • c j}

def Spans {k n : ℕ} {Fq : Type*} [Field Fq]
    (c : Fin n → (Fin k → Fq)) (s : Finset (Fin n)) : Prop :=
  ∀ v : Fin k → Fq, ∃ a : Fin n → Fq, v = ∑ j ∈ s, a j • c j

def IsCanonical {k n : ℕ} {Fq : Type*} [Field Fq]
    (c : Fin n → (Fin k → Fq)) (r d : ℕ) : Prop :=
  ∃ I s t : Finset (Fin n),
    I.card = k ∧ s.card = k / r ∧ t.card = d - 2 ∧
    Disjoint I s ∧ Disjoint I t ∧ Disjoint s t ∧
    I ∪ s ∪ t = Finset.univ ∧ Spans c I ∧
    (∀ i ∈ s, wtVec (c i) = r) ∧
    (∀ i ∈ t, wtVec (c i) = k) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (Finset.univ.filter fun a => c i a ≠ 0)
        (Finset.univ.filter fun a => c j a ≠ 0)) ∧
    (∀ a : Fin k, ∃ i ∈ s, c i a ≠ 0)

def claim_1 : Prop :=
  ∀ (Fq : Type) [Field Fq] (k r d n : ℕ)
    (c : Fin n → (Fin k → Fq)) (I s t : Finset (Fin n)),
    IsCanonical c r d →
    I.card = k → s.card = k / r → t.card = d - 2 →
    Disjoint I s → Disjoint I t → Disjoint s t →
    I ∪ s ∪ t = Finset.univ → Spans c I →
    (∀ i ∈ s, wtVec (c i) = r) →
    (∀ i ∈ t, wtVec (c i) = k) →
    ∀ i ∈ t,
      ∃ (L : Finset (Fin n)) (lam : Fin n → Fq),
        L.card = locPt c i ∧ c i = ∑ j ∈ L, lam j • c j

end Audit.A3755s39
