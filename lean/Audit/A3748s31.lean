import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s31

def suppVec {k : Nat} {F : Type*} [Zero F] [DecidableEq F]
    (x : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i ≠ 0)

def neigh {k h : Nat} (E : Fin k → Fin h → Prop) [DecidableRel E]
    (j : Fin h) : Finset (Fin k) :=
  Finset.univ.filter (fun i => E i j)

def gammaJ {k h : Nat} (E : Fin k → Fin h → Prop) [DecidableRel E]
    (I' : Finset (Fin k)) (J : Finset (Fin h)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => j ∈ J ∧ ∃ i ∈ I', E i j)

def perfectMatching {k h : Nat} (E : Fin k → Fin h → Prop)
    (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ f : I → J, Function.Bijective f ∧ ∀ x : I, E (f x : Fin k) (x : Fin h)

def submatrixInvertible {k h : Nat} {F : Type*} [Field F]
    (c : Fin h → Fin k → F) (I : Finset (Fin h)) (J : Finset (Fin k)) : Prop :=
  ∃ N : Matrix I J F,
    (Matrix.of (fun a : J => fun b : I => c (b : Fin h) (a : Fin k))) * N = 1 ∧
    N * (Matrix.of (fun a : J => fun b : I => c (b : Fin h) (a : Fin k))) = 1

def generalPosition {k h : Nat} {F : Type*} [Field F]
    (E : Fin k → Fin h → Prop) (c : Fin h → Fin k → F) : Prop :=
  ∀ (I : Finset (Fin h)) (J : Finset (Fin k)),
    perfectMatching E I J → submatrixInvertible c I J

def suppSpace {k : Nat} {F : Type*} [Field F] [DecidableEq F]
    (V : Submodule F (Fin k → F)) : Set (Finset (Fin k)) :=
  {S | ∃ v ∈ V, suppVec v = S}

def claim_1 : Prop :=
  ∀ (n k h q : Nat) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (E : Fin k → Fin h → Prop) [DecidableRel E]
    (c : Fin h → Fin k → F),
    n = k + h →
    q = Fintype.card F → n ≤ q →
    (∀ j : Fin h, suppVec (c j) = neigh E j) →
    generalPosition E c →
    suppSpace (Submodule.span F (Finset.univ.image c)) =
      {T | ∃ (J : Finset (Fin h)) (I : Finset (Fin k)),
          (∀ I' : Finset (Fin k), I' ⊆ I → (gammaJ E I' J).card > I'.card) ∧
          T = (J.biUnion (fun j => neigh E j)) \ I}

end Audit.A3748s31
