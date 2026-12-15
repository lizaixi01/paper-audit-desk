import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s9

def colonElem {R : Type*} [CommRing R] (I : Ideal R) (c : R) : Ideal R :=
  I.colon (Ideal.span {c})

def assSet {R : Type*} [CommRing R] (I : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, p = colonElem I c}

def minPrimes {R : Type*} [CommRing R] (I : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ I ≤ p ∧ ∀ q, q.IsPrime → I ≤ q → q ≤ p → q = p}

noncomputable def edgeIdeal {K V : Type*} [CommSemiring K] (G : SimpleGraph V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span {f : MvPolynomial V K | ∃ u v : V, G.Adj u v ∧
    f = MvPolynomial.X u * MvPolynomial.X v}

noncomputable def maxIdeal {K V : Type*} [CommSemiring K] :
    Ideal (MvPolynomial V K) :=
  Ideal.span (Set.range (MvPolynomial.X : V → MvPolynomial V K))

def isLeaf {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u : V, G.Adj v u ∧ ∀ w : V, G.Adj v w → w = u

def claim_1 : Prop :=
  ∀ (K V : Type) [Field K] [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected →
    ∃ (k : ℕ) (s : Fin (2 * k + 1) → V),
      Function.Injective s ∧
      (∀ i : Fin (2 * k + 1), G.Adj (s i) (s (i + 1))) ∧
      (∀ v : V, (∀ i : Fin (2 * k + 1), s i ≠ v) → isLeaf G v) →
      ∀ t : ℕ, k + 1 ≤ t →
        assSet (edgeIdeal G ^ t) = minPrimes (edgeIdeal G) ∪ {maxIdeal (K := K) (V := V)} ∧
        ∃ (d : V →₀ ℕ) (c : MvPolynomial V K),
          c = MvPolynomial.monomial d 1 ∧
          MvPolynomial.totalDegree c = 2 * t - 1 ∧
          maxIdeal (K := K) (V := V) = colonElem (edgeIdeal G ^ t) c

end Audit.A3561s9
