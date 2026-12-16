import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s13

def JointlyCoprime {S : Type*} [CommRing S] {ι : Type*} (P : ι → S) : Prop :=
  ¬ ∃ y : S, Irreducible y ∧ ∀ i, y ∣ P i

noncomputable def specFun {R : Type*} [CommRing R] {n : ℕ} (a : R) :
    Fin (n + 1) → MvPolynomial (Fin n) R :=
  fun i => Fin.lastCases (motive := fun _ => MvPolynomial (Fin n) R)
    (MvPolynomial.C a) (fun j => MvPolynomial.X j) i

noncomputable def specPoly {R : Type*} [CommRing R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) (a : R) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (specFun a) P

def claim_1 : Prop :=
  ∀ (J d : ℕ), ∃ C : ℕ, ∀ (R : Type*) [CommRing R] [IsDomain R]
      [UniqueFactorizationMonoid R] (n : ℕ)
      (P : Fin J → MvPolynomial (Fin (n + 1)) R),
    (∀ j, P j ≠ 0) →
    (∀ j, (P j).totalDegree ≤ d) →
    JointlyCoprime P →
    let Bad : Set R :=
      {a | (∃ j, specPoly (P j) a = 0) ∨
        ¬ JointlyCoprime (fun j => specPoly (P j) a)}
    Bad.Finite ∧ Bad.ncard ≤ C

end Audit.A3138s13
