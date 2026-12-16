import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s9

noncomputable def edgeIdealOfGraph (K : Type) [Field K] (n : ℕ)
    (G : SimpleGraph (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {m | ∃ i j : Fin n, G.Adj i j ∧ m = MvPolynomial.X i * MvPolynomial.X j}

noncomputable def gradedMaximalIdeal (K : Type) [Field K] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))

def idealColonIdeal (R : Type) [CommRing R] (J : Ideal R) (c : R) : Ideal R :=
  Submodule.comap (LinearMap.mulLeft R c) J

def assPrimesOfQuotient (R : Type) [CommRing R] (J : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, idealColonIdeal R J c = p}

def minPrimesOfQuotient (R : Type) [CommRing R] (J : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ J ≤ p ∧
    ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p}

def isMonomialPoly (K : Type) [Field K] (n : ℕ) (c : MvPolynomial (Fin n) K) : Prop :=
  ∃ s : Fin n →₀ ℕ, c = MvPolynomial.monomial s 1

def isLeafVertex (n : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∃ y : Fin n, G.Adj x y ∧ ∀ z : Fin n, G.Adj x z → z = y

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (G : SimpleGraph (Fin n)),
    G.Connected →
    ∀ k : ℕ,
      (∃ (v : Fin n) (w : G.Walk v v),
        w.IsCycle ∧ w.length = 2 * k + 1 ∧
          ∀ x : Fin n, x ∉ w.support → isLeafVertex n G x) →
      ∀ t : ℕ, k + 1 ≤ t →
        assPrimesOfQuotient (MvPolynomial (Fin n) K) ((edgeIdealOfGraph K n G) ^ t)
          = minPrimesOfQuotient (MvPolynomial (Fin n) K) (edgeIdealOfGraph K n G)
            ∪ {gradedMaximalIdeal K n} ∧
        ∃ c : MvPolynomial (Fin n) K,
          isMonomialPoly K n c ∧ MvPolynomial.totalDegree c = 2 * t - 1 ∧
            gradedMaximalIdeal K n
              = idealColonIdeal (MvPolynomial (Fin n) K) ((edgeIdealOfGraph K n G) ^ t) c

end Audit.A3561s9
