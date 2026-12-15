import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s26

def AssMem {R : Type} [CommRing R] (I : Ideal R) (t : ℕ) (p : Ideal R) : Prop :=
  p.IsPrime ∧ ∃ c : R, ∀ x : R, x ∈ p ↔ x * c ∈ I ^ t

def NormallyTorsionFree {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ i : ℕ, 1 ≤ i → ∀ p : Ideal R, AssMem I i p → AssMem I 1 p

def SquareFreeMonomialIdeal {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  I ≠ ⊤ ∧ ∃ S : Set (Fin n →₀ ℕ),
    (∀ s ∈ S, s ≠ 0 ∧ ∀ i, s i ≤ 1) ∧
    I = Ideal.span ((fun s => MvPolynomial.monomial s (1 : K)) '' S)

def IndependentFamily {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ) : Prop :=
  ∃ s : Fin r → (Fin n →₀ ℕ),
    (∀ i, s i ≠ 0 ∧ ∀ k, s i k ≤ 1 ∧ MvPolynomial.monomial (s i) (1 : K) ∈ I) ∧
    ∀ i j : Fin r, i ≠ j → ∀ k, s i k = 0 ∨ s j k = 0

def IsMonomialGrade {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) (β : ℕ) : Prop :=
  IndependentFamily I β ∧ ∀ r : ℕ, IndependentFamily I r → r ≤ β

def IsMinor {n : ℕ} {K : Type} [Field K]
    (J I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∃ S : Finset (Fin n),
    J = Ideal.map
      (MvPolynomial.aeval
        (fun i => if i ∈ S then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)).toRingHom I) ∨
  (∃ S : Finset (Fin n),
    J = Ideal.map
      (MvPolynomial.aeval
        (fun i => if i ∈ S then (1 : MvPolynomial (Fin n) K) else MvPolynomial.X i)).toRingHom I)

def IsProperMinor {n : ℕ} {K : Type} [Field K]
    (J I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∃ S : Finset (Fin n), S.Nonempty ∧
    J = Ideal.map
      (MvPolynomial.aeval
        (fun i => if i ∈ S then (0 : MvPolynomial (Fin n) K) else MvPolynomial.X i)).toRingHom I) ∨
  (∃ S : Finset (Fin n), S.Nonempty ∧
    J = Ideal.map
      (MvPolynomial.aeval
        (fun i => if i ∈ S then (1 : MvPolynomial (Fin n) K) else MvPolynomial.X i)).toRingHom I)

def HasPackingProperty {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∃ β : ℕ, IsMonomialGrade I β ∧ (β : ℕ∞) = I.height) ∧
  ∀ J : Ideal (MvPolynomial (Fin n) K), IsMinor J I →
    ∃ β : ℕ, IsMonomialGrade J β ∧ (β : ℕ∞) = J.height

def IsMinimalPrimeOf {R : Type} [CommRing R] (p I : Ideal R) : Prop :=
  p.IsPrime ∧ I ≤ p ∧
  ∀ q : Ideal R, q.IsPrime → I ≤ q → q ≤ p → q = p

def IsUnmixed {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  ∀ p q : Ideal R, IsMinimalPrimeOf p I → IsMinimalPrimeOf q I → p.height = q.height

def claim_1 : Prop :=
  ∀ {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (β₁ : ℕ),
    SquareFreeMonomialIdeal I →
    (∀ J : Ideal (MvPolynomial (Fin n) K), IsProperMinor J I → NormallyTorsionFree J) →
    IsMonomialGrade I β₁ →
    (∀ t : ℕ, t ≤ β₁ →
      Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ∉
        {p : Ideal (MvPolynomial (Fin n) K) | AssMem I t p}) ∧
    (¬ HasPackingProperty I →
      Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K)) ∈
        {p : Ideal (MvPolynomial (Fin n) K) | AssMem I (β₁ + 1) p}) ∧
    (IsUnmixed I → HasPackingProperty I → NormallyTorsionFree I)

end Audit.A3561s26
