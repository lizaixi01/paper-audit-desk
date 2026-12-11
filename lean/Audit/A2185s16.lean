import Mathlib

set_option autoImplicit false

namespace Audit.A2185s16

noncomputable def monomialPrime (K : Type) [Field K] {n : ℕ} (A : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {x : MvPolynomial (Fin n) K | ∃ i : Fin n, i ∈ A ∧ x = MvPolynomial.X i}

noncomputable def veroneseIdeal (K : Type) [Field K] {n : ℕ} (d : ℕ) (a : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {x : MvPolynomial (Fin n) K |
    ∃ u : Fin n →₀ ℕ, (∑ i, u i = d) ∧ (∀ i, u i ≤ a i) ∧
      x = MvPolynomial.monomial u 1}

def isAssoc {R : Type} [CommRing R] (P J : Ideal R) : Prop :=
  ∃ x : R, x ∉ J ∧ ∀ y : R, y * x ∈ J ↔ y ∈ P

def assSet {R : Type} [CommRing R] (I : Ideal R) (k : ℕ) : Set (Ideal R) :=
  {P | isAssoc P (I ^ k)}

def stableAt {R : Type} [CommRing R] (I : Ideal R) (k : ℕ) : Prop :=
  ∀ ℓ : ℕ, k ≤ ℓ → assSet I ℓ = assSet I k

def isAstab {R : Type} [CommRing R] (I : Ideal R) (t : ℕ) : Prop :=
  stableAt I t ∧ ∀ k : ℕ, k < t → ¬ stableAt I k

def inAssInf {R : Type} [CommRing R] (P I : Ideal R) : Prop :=
  ∃ t : ℕ, isAstab I t ∧ P ∈ assSet I t

def isPrimeIndex {R : Type} [CommRing R] (P I : Ideal R) (t : ℕ) : Prop :=
  P ∈ assSet I t ∧ ∀ k : ℕ, k < t → P ∉ assSet I k

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (n d : ℕ) (a : Fin n → ℕ) (A : Finset (Fin n)),
    0 < d →
    d ≤ ∑ i, a i →
    d < ∑ i, a i →
    1 < d →
    (∀ i, 1 ≤ a i) →
    A.Nonempty →
    inAssInf (monomialPrime K A) (veroneseIdeal K d a) →
    (∃ t : ℕ, isPrimeIndex (monomialPrime K A) (veroneseIdeal K d a) t ∧
      (t : ℤ) = ⌈((A.card : ℚ) - 1) / ((∑ i, (a i : ℚ)) - (d : ℚ))⌉) ∧
    (∃ s : ℕ, isAstab (veroneseIdeal K d a) s ∧
      (s : ℤ) = ⌈((n : ℚ) - 1) / ((∑ i, (a i : ℚ)) - (d : ℚ))⌉ ∧
      (s : ℤ) ≤ (n : ℤ) - 1)

end Audit.A2185s16
