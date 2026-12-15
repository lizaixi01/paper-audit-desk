import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2185s9

noncomputable def PF {n : ℕ} {K : Type} [Field K] (A : Finset (Fin n)) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((fun i => MvPolynomial.X i) '' (A : Set (Fin n)))

noncomputable def AssSet {n : ℕ} {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | P.IsPrime ∧ ∃ x : MvPolynomial (Fin n) K, ∀ r : MvPolynomial (Fin n) K, r * x ∈ I ↔ r ∈ P}

def IsTransversalPolymatroidalIdeal {n : ℕ} {K : Type} [Field K] (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ r : ℕ, ∃ Fam : Fin r → Finset (Fin n), 1 ≤ r ∧ (∀ i : Fin r, (Fam i).Nonempty) ∧ I = ∏ i : Fin r, PF (Fam i)

def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (ℱ : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∉ ℱ →
    (∀ A : Finset (Fin n), A ∈ ℱ → ∀ B : Finset (Fin n), B ∈ ℱ → A ∩ B ≠ ∅ → A ∪ B ∈ ℱ) →
    ((∃ I : Ideal (MvPolynomial (Fin n) K), IsTransversalPolymatroidalIdeal I ∧ AssSet I = {P | ∃ A : Finset (Fin n), A ∈ ℱ ∧ P = PF A}) ∧
    (∀ I : Ideal (MvPolynomial (Fin n) K), IsTransversalPolymatroidalIdeal I → ∀ A : Finset (Fin n), ∀ B : Finset (Fin n), PF A ∈ AssSet I → PF B ∈ AssSet I → A ∩ B ≠ ∅ → PF (A ∪ B) ∈ AssSet I))

end Audit.A2185s9
