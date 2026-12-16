import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2185s16

noncomputable def veroneseIdeal (n : ℕ) (K : Type*) [Field K] (d : ℕ) (a : Fin n → ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {p | ∃ u : Fin n → ℕ, (∀ i, u i ≤ a i) ∧ ∑ i, u i = d ∧
    p = ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (u i)}

noncomputable def monomialPrime (n : ℕ) (K : Type*) [Field K] (A : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {x | ∃ i ∈ A, x = MvPolynomial.X i}

noncomputable def assSet (n : ℕ) (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | P.IsPrime ∧ ∃ x : MvPolynomial (Fin n) K, x ∉ I ∧
    ∀ r : MvPolynomial (Fin n) K, r ∈ P ↔ r * x ∈ I}

noncomputable def assInfSet (n : ℕ) (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | ∃ k₀ : ℕ, 1 ≤ k₀ ∧ (∀ k : ℕ, k₀ ≤ k → assSet n K (I ^ k) = assSet n K (I ^ k₀)) ∧
    P ∈ assSet n K (I ^ k₀)}

noncomputable def astabVal (n : ℕ) (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∀ l : ℕ, k ≤ l → assSet n K (I ^ l) = assSet n K (I ^ k)}

noncomputable def primeStabIndex (n : ℕ) (K : Type*) [Field K]
    (P I : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ P ∈ assSet n K (I ^ k)}

def claim_1 : Prop :=
  ∀ (n d : ℕ) (K : Type*) [Field K] (a : Fin n → ℕ) (A : Finset (Fin n)),
    d < ∑ i, a i → 1 < d → (∀ i, 1 ≤ a i) →
    monomialPrime n K A ∈ assInfSet n K (veroneseIdeal n K d a) →
    primeStabIndex n K (monomialPrime n K A) (veroneseIdeal n K d a) =
        Nat.ceil (((A.card : ℚ) - 1) / ((∑ i, a i : ℚ) - (d : ℚ))) ∧
    astabVal n K (veroneseIdeal n K d a) =
        Nat.ceil (((n : ℚ) - 1) / ((∑ i, a i : ℚ) - (d : ℚ))) ∧
    astabVal n K (veroneseIdeal n K d a) ≤ n - 1

end Audit.A2185s16
