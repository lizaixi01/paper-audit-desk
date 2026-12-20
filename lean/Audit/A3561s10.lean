import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s10

open scoped BigOperators

noncomputable def extendL {K V W : Type} [Field K] (I : Ideal (MvPolynomial V K)) : Ideal (MvPolynomial (V ⊕ W) K) := Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I
noncomputable def extendR {K V W : Type} [Field K] (I : Ideal (MvPolynomial W K)) : Ideal (MvPolynomial (V ⊕ W) K) := Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I
def squarefree {V K : Type} [Field K] (I : Ideal (MvPolynomial V K)) : Prop :=
  ∃ E : Set (V →₀ ℕ), (∀ e∈E, ∀ v, e v≤1) ∧ I=Ideal.span ((fun e => MvPolynomial.monomial e (1:K)) '' E)
def claim_1 : Prop := ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (K : Type) [Field K] (I₁ : Ideal (MvPolynomial V K)) (I₂ : Ideal (MvPolynomial W K)) (t : ℕ),
  squarefree I₁ → squarefree I₂ → 1 ≤ t →
  let I := extendL (W:=W) I₁ ⊔ extendR (V:=V) I₂
  ∀ P : Ideal (MvPolynomial (V ⊕ W) K),
    (P∈associatedPrimes (MvPolynomial (V ⊕ W) K) (MvPolynomial (V ⊕ W) K ⧸ I^t) ↔
      ∃ P₁ : Ideal (MvPolynomial V K), ∃ P₂ : Ideal (MvPolynomial W K), ∃ t₁ t₂ : ℕ,
        1 ≤ t₁ ∧ 1 ≤ t₂ ∧ (t₁-1)+(t₂-1)=t-1 ∧
        P₁∈associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I₁^t₁) ∧
        P₂∈associatedPrimes (MvPolynomial W K) (MvPolynomial W K ⧸ I₂^t₂) ∧
        P=extendL (W:=W) P₁ ⊔ extendR (V:=V) P₂)

end Audit.A3561s10
