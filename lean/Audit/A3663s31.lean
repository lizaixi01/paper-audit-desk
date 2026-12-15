import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s31

def suppVec {k : ℕ} {K : Type*} [Field K] [DecidableEq K] (v : Fin k → K) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

def gammaOf {k h : ℕ} (E : Fin k → Fin h → Prop) [DecidableRel E] (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter (fun i => E i j)

def unionGamma {k h : ℕ} (E : Fin k → Fin h → Prop) [DecidableRel E] (J : Finset (Fin h)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => ∃ j ∈ J, E i j)

def gammaOfSet {k h : ℕ} (E : Fin k → Fin h → Prop) [DecidableRel E] (I : Finset (Fin k)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => ∃ i ∈ I, E i j)

def supportsMatching {k h : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (E : Fin k → Fin h → Prop) [DecidableRel E] (c : Fin h → (Fin k → K)) : Prop :=
  ∀ j : Fin h, suppVec (c j) = gammaOf E j

def hasPerfectMatching {k h : ℕ} (E : Fin k → Fin h → Prop)
    (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ σ : Fin h → Fin k,
    (∀ j ∈ I, σ j ∈ J ∧ E (σ j) j) ∧
    (∀ j ∈ I, ∀ j' ∈ I, σ j = σ j' → j = j') ∧
    (∀ i ∈ J, ∃ j ∈ I, σ j = i)

def inGeneralPosition {k h : ℕ} {K : Type*} [Field K]
    (E : Fin k → Fin h → Prop) (c : Fin h → (Fin k → K)) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)),
    hasPerfectMatching E I J →
    LinearIndependent K (fun j : I => (fun i : J => c j.1 i.1)) ∧
    Fintype.card I = Fintype.card J

def suppOfSpan {k h : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (c : Fin h → (Fin k → K)) : Set (Finset (Fin k)) :=
  {S | ∃ v : Fin k → K, v ∈ Submodule.span K (Set.range c) ∧ S = suppVec v}

def claim_1 : Prop :=
  ∀ (k h : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (E : Fin k → Fin h → Prop) [DecidableRel E] (c : Fin h → (Fin k → K)),
    k ≤ Fintype.card K →
    supportsMatching E c →
    inGeneralPosition E c →
    suppOfSpan c =
      {S : Finset (Fin k) | ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
        S = unionGamma E J \ I ∧
        ∀ I' : Finset (Fin k), I' ⊆ I →
          (gammaOfSet E I' ∩ J).card > I'.card}

end Audit.A3663s31
