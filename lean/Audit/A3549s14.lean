import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s14

def joinSet (R : Type) [CommRing R] (I : Ideal R) : Set (R × R) :=
  Set.range (fun p : R × ↥I => (p.1, p.1 + (p.2 : R)))

def joinRing (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) :=
  Subring.closure (joinSet R I)

def joinFst (R : Type) [CommRing R] (I : Ideal R) :
    ↥(joinRing R I) →+* R :=
  (RingHom.fst R R).comp (joinRing R I).subtype

def joinSnd (R : Type) [CommRing R] (I : Ideal R) :
    ↥(joinRing R I) →+* R :=
  (RingHom.snd R R).comp (joinRing R I).subtype

def diagHom (R : Type) [CommRing R] : R →+* R × R :=
  RingHom.prod (RingHom.id R) (RingHom.id R)

def calJ1 (R : Type) [CommRing R] (I J : Ideal R) : Ideal ↥(joinRing R I) :=
  Ideal.comap (joinFst R I) J

def calJ2 (R : Type) [CommRing R] (I J : Ideal R) : Ideal ↥(joinRing R I) :=
  Ideal.comap (joinSnd R I) J

def calJ0 (R : Type) [CommRing R] (I J : Ideal R) : Ideal ↥(joinRing R I) :=
  Ideal.span {x : ↥(joinRing R I) | ∃ j ∈ J, (x : R × R) = (j, j)}

def calJ (R : Type) [CommRing R] (I J : Ideal R) : Ideal ↥(joinRing R I) :=
  calJ1 R I J ⊓ calJ2 R I J

def frakO1 (R : Type) [CommRing R] (I : Ideal R) : Ideal ↥(joinRing R I) :=
  Ideal.comap (joinFst R I) ⊥

def idealProd (R : Type) [CommRing R] (J K : Ideal R) : Ideal (R × R) :=
  Ideal.comap (RingHom.fst R R) J ⊓ Ideal.comap (RingHom.snd R R) K

def liesOver (R : Type) [CommRing R] (I : Ideal R) (P : Ideal R)
    (Q : Ideal ↥(joinRing R I)) : Prop :=
  Ideal.comap (diagHom R) (Ideal.map (joinRing R I).subtype Q) = P

def resFieldIso (A : Type) [CommRing A] (B : Type) [CommRing B]
    (P : Ideal A) (Q : Ideal B) : Prop :=
  ∀ [hP : P.IsPrime] [hQ : Q.IsPrime],
    Nonempty (P.ResidueField ≃+* Q.ResidueField)

def resFieldIso3 (A : Type) [CommRing A] (B : Type) [CommRing B]
    (C : Type) [CommRing C] (P : Ideal A) (Q : Ideal B) (Q' : Ideal C) : Prop :=
  ∀ [hP : P.IsPrime] [hQ : Q.IsPrime] [hQ' : Q'.IsPrime],
    Nonempty (P.ResidueField ≃+* Q.ResidueField) ∧
      Nonempty (P.ResidueField ≃+* Q'.ResidueField)

def locIso (A : Type) [CommRing A] (B : Type) [CommRing B]
    (P : Ideal A) (Q : Ideal B) : Prop :=
  ∀ [hP : P.IsPrime] [hQ : Q.IsPrime],
    Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime Q)

def quotientIso (A : Type) [CommRing A] (B : Type) [CommRing B]
    (P : Ideal A) (Q : Ideal B) : Prop :=
  Nonempty ((A ⧸ P) ≃+* (B ⧸ Q))

def localRingWithMax (A : Type) [CommRing A] (M : Ideal A) : Prop :=
  M.IsMaximal ∧ ∀ J : Ideal A, J.IsMaximal → J = M

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊥ → I ≠ ⊤ →
    (∀ (P : Ideal R) [hP : P.IsPrime],
      ((calJ1 R I P).IsPrime ∧ (calJ2 R I P).IsPrime ∧
        ∀ Q : Ideal ↥(joinRing R I), Q.IsPrime → liesOver R I P Q →
          Q = calJ1 R I P ∨ Q = calJ2 R I P) ∧
      (I ≤ P → calJ1 R I P = calJ2 R I P ∧ calJ1 R I P = calJ R I P ∧
        calJ1 R I P = Ideal.radical (calJ0 R I P) ∧
        resFieldIso R ↥(joinRing R I) P (calJ R I P)) ∧
      (¬ I ≤ P → calJ1 R I P ≠ calJ2 R I P ∧
        calJ R I P = Ideal.radical (calJ0 R I P) ∧
        resFieldIso3 R ↥(joinRing R I) ↥(joinRing R I) P (calJ1 R I P) (calJ2 R I P)) ∧
      (P.IsMaximal → (calJ1 R I P).IsMaximal ∧ (calJ2 R I P).IsMaximal) ∧
      (∀ M : Ideal R, localRingWithMax R M →
        localRingWithMax ↥(joinRing R I) (calJ R I M) ∧
          calJ R I M = Ideal.radical (calJ0 R I M) ∧ calJ R I M = calJ1 R I M) ∧
      ((∀ x : R, x ^ 2 = 0 → x = 0) ↔
        ∀ x : ↥(joinRing R I), x ^ 2 = 0 → x = 0)) ∧
    (∀ Q : Ideal ↥(joinRing R I), Q.IsPrime →
      (¬ frakO1 R I ≤ Q →
        ∃ P : Ideal R, P.IsPrime ∧
          Ideal.comap (diagHom R) (Ideal.map (joinRing R I).subtype Q) = P ∧
          ¬ I ≤ P ∧
          ∃ Q' : Ideal (R × R), Q'.IsPrime ∧ Q' = idealProd R ⊤ P ∧
            Ideal.comap (joinRing R I).subtype Q' = Q ∧
            (∀ Q'' : Ideal (R × R), Q''.IsPrime →
              Ideal.comap (joinRing R I).subtype Q'' = Q → Q'' = Q') ∧
            Q = calJ2 R I P ∧ calJ1 R I P ≠ calJ2 R I P ∧
            locIso ↥(joinRing R I) (R × R) Q Q' ∧
            locIso (R × R) R Q' P ∧
            resFieldIso ↥(joinRing R I) R Q P) ∧
      (frakO1 R I ≤ Q →
        ∃ P : Ideal R, P.IsPrime ∧ Q = calJ1 R I P ∧
          (∀ P' : Ideal R, Q = Ideal.comap (joinFst R I) P' ↔ P' = P) ∧
          (I ≤ P → Q = calJ1 R I P ∧ Q = calJ2 R I P) ∧
          (¬ I ≤ P → Q = calJ1 R I P ∧ calJ1 R I P ≠ calJ2 R I P) ∧
          quotientIso ↥(joinRing R I) R Q P ∧
          resFieldIso ↥(joinRing R I) R Q P))

end Audit.A3549s14
