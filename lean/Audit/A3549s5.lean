import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s5

/-- The amalgamated duplication R ⋈ E := {(r, r+e) | r ∈ R, e ∈ E},
represented as the subtype of R × A of pairs p with p.2 - f p.1 ∈ E
(here A plays the role of the overring R + E). -/
def AmalDup (R A : Type) [CommRing R] [CommRing A] (f : R →+* A) (E : Ideal A) : Type :=
  {p : R × A // p.2 - f p.1 ∈ E}

/-- The map v : R × (R+E) → R × ((R+E)/E), v(x, r+e) := (x, r+E). -/
def vb (R A : Type) [CommRing R] [CommRing A] (E : Ideal A) :
    (R × A) →+* (R × (A ⧸ E)) :=
  RingHom.prodMap (RingHom.id R) (Ideal.Quotient.mk E)

/-- The map u : R → R × ((R+E)/E), u(r) := (r, r+E). -/
def ub (R A : Type) [CommRing R] [CommRing A] (f : R →+* A) (E : Ideal A) :
    R →+* (R × (A ⧸ E)) :=
  RingHom.prod (RingHom.id R) ((Ideal.Quotient.mk E).comp f)

def claim_1 : Prop :=
  ∀ (R A : Type) [CommRing R] [CommRing A] (f : R →+* A) (E : Ideal A),
    Function.Injective f →
    (∀ a : A, ∃ r : R, a - f r ∈ E) →
    (∀ p : R × A, (vb R A E p ∈ Set.range (ub R A f E)) ↔ p.2 - f p.1 ∈ E) ∧
    ∃ (_ : CommRing (AmalDup R A f E)),
      ∃ (v' : AmalDup R A f E →+* R) (u' : AmalDup R A f E →+* R × A),
        (∀ d : AmalDup R A f E, v' d = d.val.1) ∧
        (∀ d : AmalDup R A f E, u' d = d.val) ∧
        Function.Surjective v' ∧
        Function.Injective u' ∧
        (vb R A E).comp u' = (ub R A f E).comp v' ∧
        (∀ (C : Type) [CommRing C] (p : C →+* R) (q : C →+* R × A),
          (vb R A E).comp q = (ub R A f E).comp p →
          ∃! h : C →+* AmalDup R A f E, v'.comp h = p ∧ u'.comp h = q)

end Audit.A3549s5
