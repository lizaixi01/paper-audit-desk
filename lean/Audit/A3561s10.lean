import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s10

open MvPolynomial

def isMonomialElem {σ : Type*} {K : Type*} [CommRing K]
    (p : MvPolynomial σ K) : Prop :=
  ∃ (s : σ →₀ ℕ) (a : K), p = MvPolynomial.monomial s a

def IsMonomialIdeal {σ : Type*} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ G : Set (MvPolynomial σ K), (∀ g ∈ G, isMonomialElem g) ∧ I = Ideal.span G

def IsSquarefreeMonomialIdeal {σ : Type*} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ G : Set (MvPolynomial σ K),
    (∀ g ∈ G, ∃ s : Finset σ, g = MvPolynomial.monomial (s.sum fun i => Finsupp.single i 1) 1)
      ∧ I = Ideal.span G

def colonByElem {R : Type*} [CommRing R] (I : Ideal R) (c : R) : Ideal R :=
  Submodule.comap (LinearMap.mulLeft R c) I

def AssQuot {R : Type*} [CommRing R] (I : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, p = colonByElem I c}

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (r s : ℕ) (t : ℕ),
    ∀ (I₁ : Ideal (MvPolynomial (Fin r) K)) (I₂ : Ideal (MvPolynomial (Fin s) K)),
    IsSquarefreeMonomialIdeal
      (Ideal.map (MvPolynomial.rename Sum.inl) I₁ +
        Ideal.map (MvPolynomial.rename Sum.inr) I₂) →
    ∀ (p : Ideal (MvPolynomial (Fin r ⊕ Fin s) K)),
      p ∈ AssQuot
        ((Ideal.map (MvPolynomial.rename Sum.inl) I₁ +
          Ideal.map (MvPolynomial.rename Sum.inr) I₂) ^ t) ↔
      ∃ (p₁ : Ideal (MvPolynomial (Fin r) K)) (p₂ : Ideal (MvPolynomial (Fin s) K))
        (t₁ t₂ : ℕ),
        p = Ideal.map (MvPolynomial.rename Sum.inl) p₁ +
          Ideal.map (MvPolynomial.rename Sum.inr) p₂ ∧
        p₁ ∈ AssQuot (I₁ ^ t₁) ∧ p₂ ∈ AssQuot (I₂ ^ t₂) ∧
        ((t₁ : ℤ) - 1) + ((t₂ : ℤ) - 1) = (t : ℤ) - 1

end Audit.A3561s10
