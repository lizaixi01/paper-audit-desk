import Mathlib

set_option autoImplicit false

namespace Audit.A1673s9

noncomputable def cor37PrimeIdeal (n : ℕ) (K : Type) [Field K] (A : Set (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K)) '' A)

noncomputable def cor37AssSet (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | P.IsPrime ∧ ∃ z : MvPolynomial (Fin n) K, ∀ a : MvPolynomial (Fin n) K, a * z ∈ I ↔ a ∈ P}

noncomputable def cor37Transversal (n : ℕ) (K : Type) [Field K] (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ Fm : Fin r → Set (Fin n), (∀ i, (Fm i).Nonempty) ∧ I = ∏ i, cor37PrimeIdeal n K (Fm i)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (Fam : Set (Set (Fin n))),
    ∅ ∉ Fam →
    (∀ A B : Set (Fin n), A ∈ Fam → B ∈ Fam → A ∩ B ≠ ∅ → A ∪ B ∈ Fam) →
    ((∃ I : Ideal (MvPolynomial (Fin n) K), cor37Transversal n K I ∧ cor37AssSet n K I = {P | ∃ A : Set (Fin n), A ∈ Fam ∧ P = cor37PrimeIdeal n K A}) ∧
    (∀ I : Ideal (MvPolynomial (Fin n) K), cor37Transversal n K I →
      ∀ A B : Set (Fin n), cor37PrimeIdeal n K A ∈ cor37AssSet n K I → cor37PrimeIdeal n K B ∈ cor37AssSet n K I → A ∩ B ≠ ∅ → cor37PrimeIdeal n K (A ∪ B) ∈ cor37AssSet n K I))

end Audit.A1673s9
