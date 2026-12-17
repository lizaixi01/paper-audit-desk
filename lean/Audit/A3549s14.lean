import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s14

set_option maxHeartbeats 100000 in
def duplication {R : Type} [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {xy | xy.2 - xy.1 ∈ I}
  zero_mem' := by
    change (0 : R) - 0 ∈ I
    rw [sub_self]
    exact I.zero_mem
  one_mem' := by
    change (1 : R) - 1 ∈ I
    rw [sub_self]
    exact I.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a.2 + b.2) - (a.1 + b.1) ∈ I
    rw [add_sub_add_comm]
    exact I.add_mem ha hb
  neg_mem' := by
    intro a ha
    change (-a.2) - (-a.1) ∈ I
    rw [sub_neg_eq_add, add_comm (-a.2) a.1, ← sub_eq_add_neg, ← neg_sub]
    exact I.neg_mem ha
  mul_mem' := by
    intro a b ha hb
    change a.2 - a.1 ∈ I at ha
    change b.2 - b.1 ∈ I at hb
    change a.2 * b.2 - a.1 * b.1 ∈ I
    have h := I.add_mem (I.mul_mem_left a.2 hb) (I.mul_mem_right b.1 ha)
    rw [mul_sub, sub_mul, sub_add_sub_cancel] at h
    exact h

def firstProj {R : Type} [CommRing R] (I : Ideal R) : ↥(duplication I) →+* R :=
  (RingHom.fst R R).comp (duplication I).subtype

def secondProj {R : Type} [CommRing R] (I : Ideal R) : ↥(duplication I) →+* R :=
  (RingHom.snd R R).comp (duplication I).subtype

def diagonal {R : Type} [CommRing R] (I : Ideal R) : R →+* ↥(duplication I) :=
  ((RingHom.id R).prod (RingHom.id R)).codRestrict (duplication I) fun r => by
    change r - r ∈ I
    rw [sub_self]
    exact I.zero_mem

set_option maxHeartbeats 100000 in
def primesAbove {R : Type} [CommRing R] (I P : Ideal R) [P.IsPrime] : Prop :=
  let S := ↥(duplication I)
  let P₁ := P.comap (firstProj I)
  let P₂ := P.comap (secondProj I)
  let P₀ := P.map (diagonal I)
  letI : P₁.IsPrime := Ideal.comap_isPrime (firstProj I) P
  letI : P₂.IsPrime := Ideal.comap_isPrime (secondProj I) P
  (∀ Q : Ideal S, Q.IsPrime ∧ Q.comap (diagonal I) = P ↔ Q = P₁ ∨ Q = P₂) ∧
  (I ≤ P → P₁ = P₂ ∧ P₂ = P₁ ⊓ P₂ ∧ P₁ ⊓ P₂ = P₀.radical ∧
    Nonempty (P.ResidueField ≃+* P₁.ResidueField)) ∧
  (¬ I ≤ P → P₁ ≠ P₂ ∧ P₁ ⊓ P₂ = P₀.radical ∧
    Nonempty (P.ResidueField ≃+* P₁.ResidueField) ∧
    Nonempty (P₁.ResidueField ≃+* P₂.ResidueField)) ∧
  (P.IsMaximal → P₁.IsMaximal ∧ P₂.IsMaximal)

set_option maxHeartbeats 100000 in
def localDuplication {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  ∀ (_ : IsLocalRing R),
    let S := ↥(duplication I)
    let M := IsLocalRing.maximalIdeal R
    ∃ (_ : IsLocalRing S),
      IsLocalRing.maximalIdeal S = (M.map (diagonal I)).radical ∧
        IsLocalRing.maximalIdeal S = M.comap (firstProj I)

set_option maxHeartbeats 100000 in
def localizationAlong {R S : Type} [CommRing R] [CommRing S]
    (P : Ideal R) [P.IsPrime] (Q : Ideal S) [Q.IsPrime] (f : R →+* S) : Prop :=
  ∃ e : Localization.AtPrime P ≃+* Localization.AtPrime Q,
    ∀ x : R,
      e (algebraMap R (Localization.AtPrime P) x) = algebraMap S (Localization.AtPrime Q) (f x)

set_option maxHeartbeats 100000 in
def primesBelow {R : Type} [CommRing R] (I : Ideal R)
    (Q : Ideal ↥(duplication I)) [Q.IsPrime] : Prop :=
  let S := ↥(duplication I)
  let P := Q.comap (diagonal I)
  let P₁ := P.comap (firstProj I)
  let P₂ := P.comap (secondProj I)
  let T := P.comap (RingHom.snd R R)
  let firstKernel := RingHom.ker (firstProj I)
  letI : P.IsPrime := Ideal.comap_isPrime (diagonal I) Q
  letI : T.IsPrime := Ideal.comap_isPrime (RingHom.snd R R) P
  (¬ firstKernel ≤ Q →
    (∃! U : Ideal (R × R), U.IsPrime ∧ U.comap (duplication I).subtype = Q) ∧
    T.comap (duplication I).subtype = Q ∧ ¬ I ≤ P ∧ P₁ ≠ P₂ ∧ Q = P₂ ∧
    localizationAlong Q T (duplication I).subtype ∧
    localizationAlong T P (RingHom.snd R R) ∧ Nonempty (Q.ResidueField ≃+* P.ResidueField)) ∧
  (firstKernel ≤ Q →
    (∃! J : Ideal R, J.IsPrime ∧ Q = J.comap (firstProj I)) ∧
    (I ≤ P → Q = P₁ ∧ P₁ = P₂) ∧ (¬ I ≤ P → Q = P₁ ∧ P₁ ≠ P₂) ∧
    (∃ e : (S ⧸ Q) ≃+* (R ⧸ P),
      ∀ x : S, e (Ideal.Quotient.mk Q x) = Ideal.Quotient.mk P (firstProj I x)) ∧
    Nonempty (Q.ResidueField ≃+* P.ResidueField))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ →
    (∀ (P : Ideal R) [P.IsPrime], primesAbove I P) ∧
    localDuplication I ∧ (IsReduced R ↔ IsReduced ↥(duplication I)) ∧
    (∀ (Q : Ideal ↥(duplication I)) [Q.IsPrime], primesBelow I Q)

end Audit.A3549s14
