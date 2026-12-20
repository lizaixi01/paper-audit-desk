import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2185s16

open scoped BigOperators
noncomputable def primeOn {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) '' (A : Set (Fin n)))
noncomputable def associated {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  associatedPrimes (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ I)
noncomputable def monomial {n : ℕ} (K : Type) [Field K] (u : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  ∏ i,(MvPolynomial.X i : MvPolynomial (Fin n) K)^(u i)
noncomputable def veronese {n : ℕ} (K : Type) [Field K] (d : ℕ) (a : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ u : Fin n → ℕ,(∀ i,u i ≤ a i) ∧ (∑ i,u i=d) ∧ f=monomial K u}
def eventual {n : ℕ} {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | ∃ k : ℕ,1  ≤  k ∧ (∀ j : ℕ,k ≤ j → associated (I^j)=associated (I^k)) ∧ P∈associated (I^k)}
def astab {n : ℕ} {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin n) K)) (k : ℕ) : Prop :=
  IsLeast {j : ℕ | 1  ≤  j ∧ ∀ m : ℕ,j ≤ m → associated (I^m)=associated (I^j)} k
def claim_1 : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] (a : Fin n → ℕ) (A : Finset (Fin n)),
    1  ≤  n → (d < ∑ i,a i ∧ 1 < d ∧ ∀ i,1  ≤  a i) →
    primeOn K A∈eventual (veronese K d a) →
    IsLeast {k : ℕ | 1  ≤  k ∧ primeOn K A∈associated ((veronese K d a)^k)}
      (Nat.ceil (((A.card:ℚ)-1)/((∑ i,(a i:ℚ))-(d:ℚ)))) ∧
    astab (veronese K d a) (Nat.ceil (((n:ℚ)-1)/((∑ i,(a i:ℚ))-(d:ℚ)))) ∧
    (∃ k : ℕ,astab (veronese K d a) k ∧ k ≤ n-1)

end Audit.A2185s16
