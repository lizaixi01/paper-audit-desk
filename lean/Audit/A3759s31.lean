import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s31

open scoped Classical in
noncomputable def supportVec (K : Type) [Field K] (n : Nat) (v : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0)

open scoped Classical in
noncomputable def neighborhood {k h : Nat} (G : Fin k → Fin h → Prop) (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter (fun i => G i j)

open scoped Classical in
noncomputable def neighborhoodIn {k h : Nat} (G : Fin k → Fin h → Prop) (J : Finset (Fin h))
    (I : Finset (Fin k)) : Finset (Fin h) :=
  J.filter (fun j => ∃ i ∈ I, G i j)

noncomputable def neighborhoodUnion {k h : Nat} (G : Fin k → Fin h → Prop)
    (J : Finset (Fin h)) : Finset (Fin k) :=
  J.biUnion (fun j => neighborhood G j)

def hasMatching {k h : Nat} (G : Fin k → Fin h → Prop)
    (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∃ M : Finset (Fin k × Fin h),
    M.image Prod.fst = I ∧
    M.image Prod.snd = J ∧
    (∀ p ∈ M, G p.1 p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p.1 = q.1)

def minorInvertible {K : Type} [Field K] {k h : Nat}
    (c : Fin h → (Fin k → K)) (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∀ x : Fin h → K,
    (∀ j, j ∉ J → x j = 0) →
    (∀ i ∈ I, ∑ j ∈ J, c j i * x j = 0) →
    x = 0

def generalPosition {K : Type} [Field K] {k h : Nat}
    (G : Fin k → Fin h → Prop) (c : Fin h → (Fin k → K)) : Prop :=
  ∀ I : Finset (Fin k), ∀ J : Finset (Fin h),
    hasMatching G I J → minorInvertible c I J

noncomputable def subspaceSupports {K : Type} [Field K] {k : Nat}
    (V : Submodule K (Fin k → K)) : Set (Finset (Fin k)) :=
  Set.range (fun v : V => supportVec K k (v : Fin k → K))

def claim_1 : Prop :=
  ∀ (k h n q : Nat) (K : Type) [Field K] [Fintype K]
    (G : Fin k → Fin h → Prop)
    (c : Fin h → (Fin k → K))
    (V : Submodule K (Fin k → K)),
    q = Nat.card K →
    q ≥ n →
    h = n - k →
    V = Submodule.span K (Set.range c) →
    (∀ j, supportVec K k (c j) = neighborhood G j) →
    generalPosition G c →
    subspaceSupports V =
      {s : Finset (Fin k) |
        ∃ J : Finset (Fin h), ∃ I : Finset (Fin k),
          s = neighborhoodUnion G J \ I ∧
          ∀ I' : Finset (Fin k), I' ⊆ I →
            (neighborhoodIn G J I').card > I'.card}

end Audit.A3759s31
