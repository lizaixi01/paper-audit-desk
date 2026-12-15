import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s7

def amalgamatedDuplication
    (R S : Type*) [CommRing R] [CommRing S]
    (f : R →+* S) (E : Ideal S) : Subring (R × S) :=
  Subring.closure {p : R × S | ∃ e ∈ E, p.2 = f p.1 + e}

def claim_1 : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S]
    (f : R →+* S) (E : Ideal S),
    Function.Injective f →
    (∀ s : S, s ∈ E ∨ ∃ (r : R) (e : E), s = f r + (e : S)) →
    (((IsNoetherianRing R ∧ IsNoetherianRing S) ↔ IsNoetherianRing (R × S)) ∧
      (IsNoetherianRing (R × S) ↔
        IsNoetherianRing (amalgamatedDuplication R S f E)))

end Audit.A3549s7
