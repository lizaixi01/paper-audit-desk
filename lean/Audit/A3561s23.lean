import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s23

noncomputable def monomialPrimeIdeal (V : Type) (K : Type) [CommSemiring K] (S : Finset V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span ((fun v => MvPolynomial.X v) '' (S : Set V))

noncomputable def edgeIdeal (V : Type) (K : Type) [CommSemiring K] (G : SimpleGraph V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span {m | ∃ u v : V, G.Adj u v ∧ m = MvPolynomial.X u * MvPolynomial.X v}

def colonIdeal (R : Type) [CommRing R] (I J : Ideal R) : Ideal R where
  carrier := {r | ∀ s ∈ J, r * s ∈ I}
  add_mem' := by
    intro a b ha hb s hs
    rw [add_mul]
    exact I.add_mem (ha s hs) (hb s hs)
  zero_mem' := by
    intro s hs
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := by
    intro a b hb s hs
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left a (hb s hs)

def assSet (R : Type) [CommRing R] (I : Ideal R) (t : Nat) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, p = colonIdeal R (I ^ t) (Ideal.span {c})}

def minSet (R : Type) [CommRing R] (I : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ I ≤ p ∧ ∀ q : Ideal R, q.IsPrime → I ≤ q → q ≤ p → q = p}

def isIndexOfStability (R : Type) [CommRing R] (I : Ideal R) (N : Nat) : Prop :=
  0 < N ∧ (∀ t : Nat, N ≤ t → assSet R I t = assSet R I N) ∧
    ∀ m : Nat, 0 < m → m < N → ¬ (∀ t : Nat, m ≤ t → assSet R I t = assSet R I m)

def isMinVertexCoverOfRemaining (V : Type) [DecidableEq V] (G : SimpleGraph V)
    (C Cov : Finset V) : Prop :=
  Disjoint C Cov ∧
    (∀ u v : V, G.Adj u v → u ∉ C → v ∉ C → u ∈ Cov ∨ v ∈ Cov) ∧
    ∀ D : Finset V, D ⊂ Cov →
      ¬ (∀ u v : V, G.Adj u v → u ∉ C → v ∉ C → u ∈ D ∨ v ∈ D)

noncomputable def neighFinset (V : Type) [Fintype V] (G : SimpleGraph V) (x : V) : Finset V :=
  @Finset.filter V (fun u => G.Adj x u) (Classical.decPred _) (@Finset.univ V _)

inductive starColored (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V) :
    Nat → Finset V → Prop
  | base (k t : Nat) (v : V) (w : G.Walk v v) (hw : w.IsCycle)
      (hl : w.length = 2 * k + 1) (ht : k + 1 ≤ t) :
      starColored V G t w.support.toFinset
  | step (t : Nat) (C : Finset V) (h : starColored V G t C) (x : V) :
      starColored V G (t + 1) (C ∪ {x} ∪ neighFinset V G x)

noncomputable def starSet (V : Type) (K : Type) [CommSemiring K] [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (t : Nat) : Set (Ideal (MvPolynomial V K)) :=
  {p | ∃ C Cov : Finset V, starColored V G t C ∧
    isMinVertexCoverOfRemaining V G C Cov ∧ p = monomialPrimeIdeal V K (C ∪ Cov)}

def oddCycleLengths (V : Type) (G : SimpleGraph V) : Set Nat :=
  {l | ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = l ∧ Odd l}

def smallestOddCycleLength (V : Type) (G : SimpleGraph V) (l : Nat) : Prop :=
  l ∈ oddCycleLengths V G ∧ ∀ m : Nat, m ∈ oddCycleLengths V G → l ≤ m

def oddCycleEdgeSupports (V : Type) [DecidableEq V] (G : SimpleGraph V) :
    Set (Finset (Sym2 V)) :=
  {S | ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ Odd w.length ∧ w.edges.toFinset = S}

def uniqueOddCycle (V : Type) [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃! S : Finset (Sym2 V), S ∈ oddCycleEdgeSupports V G

noncomputable def leafCount (V : Type) [Fintype V] (G : SimpleGraph V) : Nat :=
  (@Finset.filter V (fun v => (neighFinset V G v).card = 1) (Classical.decPred _)
    (@Finset.univ V _)).card

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), G.Connected → ¬ G.Colorable 2 →
    ∀ N : Nat, isIndexOfStability (MvPolynomial V K) (edgeIdeal V K G) N →
      (assSet (MvPolynomial V K) (edgeIdeal V K G) N =
          minSet (MvPolynomial V K) (edgeIdeal V K G) ∪ starSet V K G N) ∧
      (∀ k : Nat, smallestOddCycleLength V G (2 * k + 1) →
        (N : Int) ≤ (Fintype.card V : Int) - (k : Int) - (leafCount V G : Int)) ∧
      (uniqueOddCycle V G →
        (∀ t : Nat, 0 < t → assSet (MvPolynomial V K) (edgeIdeal V K G) t =
          minSet (MvPolynomial V K) (edgeIdeal V K G) ∪ starSet V K G t) ∧
        (∀ t : Nat, assSet (MvPolynomial V K) (edgeIdeal V K G) t ⊆
          assSet (MvPolynomial V K) (edgeIdeal V K G) (t + 1))) ∧
      (∀ (p : Ideal (MvPolynomial V K)),
        p ∈ assSet (MvPolynomial V K) (edgeIdeal V K G) N →
        ∀ N0 : Nat, 0 < N0 → p ∈ starSet V K G N0 →
          (∀ m : Nat, 0 < m → m < N0 → p ∉ starSet V K G m) →
          ∀ t : Nat, N0 ≤ t → p ∈ assSet (MvPolynomial V K) (edgeIdeal V K G) t)

end Audit.A3561s23
