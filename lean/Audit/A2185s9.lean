import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2185s9

open scoped BigOperators
noncomputable def primeOn {n : ℕ} (K : Type) [Field K] (A : Finset (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) '' (A : Set (Fin n)))
noncomputable def associated {n : ℕ} {K : Type} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  associatedPrimes (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K ⧸ I)
def transversal {n : ℕ} {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ (r : ℕ) (F : Fin r → Finset (Fin n)),1 ≤ r ∧ (∀ i,(F i).Nonempty) ∧
    I=∏ i,primeOn K (F i)
def claim_1 : Prop :=
  ∀ n : ℕ,1 ≤ n → ∀ (K : Type) [Field K],
    (∀ F : Set (Finset (Fin n)),∅∉F →
      (∀ A∈F,∀ B∈F,¬Disjoint A B → A∪B∈F) →
      ∃ I : Ideal (MvPolynomial (Fin n) K),transversal I ∧ associated I=(fun A => primeOn K A) '' F) ∧
    (∀ I : Ideal (MvPolynomial (Fin n) K),transversal I →
      ∀ A B : Finset (Fin n),primeOn K A∈associated I → primeOn K B∈associated I →
        ¬Disjoint A B → primeOn K (A∪B)∈associated I)

end Audit.A2185s9
