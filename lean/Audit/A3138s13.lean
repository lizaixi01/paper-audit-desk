import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s13

def JointlyCoprime {σ ι R : Type} [CommRing R]
    (P : ι → MvPolynomial σ R) : Prop :=
  ∀ q : MvPolynomial σ R, Irreducible q → ¬ (∀ j, q ∣ P j)

noncomputable def specLast {D : ℕ} {R : Type} [CommRing R] (x : R)
    (P : MvPolynomial (Fin (D + 1)) R) : MvPolynomial (Fin D) R :=
  MvPolynomial.aeval
    (fun i : Fin (D + 1) =>
      if h : i.val < D then (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin D) R)
      else (MvPolynomial.C x : MvPolynomial (Fin D) R)) P

def claim_1 : Prop :=
  ∃ C : ℕ → ℕ → ℕ,
    ∀ (J d D : ℕ) (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
      (P : Fin J → MvPolynomial (Fin (D + 1)) R),
      (∀ j, P j ≠ 0) →
      (∀ j, (P j).totalDegree ≤ d) →
      JointlyCoprime P →
      ∃ S : Finset R, S.card ≤ C J d ∧
        ∀ x : R, x ∉ S →
          (∀ j, specLast x (P j) ≠ 0) ∧
          JointlyCoprime (fun j => specLast x (P j))

end Audit.A3138s13
