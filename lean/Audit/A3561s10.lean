import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s10

noncomputable def extIdeal {K : Type} {σ τ : Type} [CommRing K] (f : σ → τ)
    (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial τ K) :=
  Ideal.map ((MvPolynomial.rename f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom) I

def SquarefreeMonomialIdeal {K : Type} {σ : Type} [CommRing K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ T : Set (MvPolynomial σ K), I = Ideal.span T ∧
    ∀ f ∈ T, ∃ s : Finset σ, f = ∏ i ∈ s, MvPolynomial.X i

def IsAssPrime {R : Type} [CommRing R] (p : Ideal R) (J : Ideal R) : Prop :=
  p.IsPrime ∧ ∃ c : R, ∀ x : R, x ∈ p ↔ x * c ∈ J

noncomputable def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (r s : ℕ)
    (I₁ : Ideal (MvPolynomial (Fin r) K))
    (I₂ : Ideal (MvPolynomial (Fin s) K))
    (I : Ideal (MvPolynomial (Fin r ⊕ Fin s) K)),
    SquarefreeMonomialIdeal I →
    I = extIdeal Sum.inl I₁ + extIdeal Sum.inr I₂ →
    ∀ (t : ℕ) (p : Ideal (MvPolynomial (Fin r ⊕ Fin s) K)),
      IsAssPrime p (I ^ t) ↔
        ∃ (t₁ t₂ : ℕ)
          (p₁ : Ideal (MvPolynomial (Fin r) K))
          (p₂ : Ideal (MvPolynomial (Fin s) K)),
          ((t₁ : ℤ) - 1) + ((t₂ : ℤ) - 1) = (t : ℤ) - 1 ∧
          p = extIdeal Sum.inl p₁ + extIdeal Sum.inr p₂ ∧
          IsAssPrime p₁ (I₁ ^ t₁) ∧ IsAssPrime p₂ (I₂ ^ t₂)

end Audit.A3561s10
