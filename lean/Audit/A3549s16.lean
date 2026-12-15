import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s16

def amalgamatedDupSet (R : Type*) [CommRing R] (I : Ideal R) : Set (R × R) :=
  {p | p.1 - p.2 ∈ I}

def amalgamatedDupV (R : Type*) [CommRing R] (I : Ideal R)
    (p : R × R) : R ⧸ I :=
  Ideal.Quotient.mk I p.1

def amalgamatedDupW (R : Type*) [CommRing R] (I : Ideal R)
    (p : R × R) : R ⧸ I :=
  Ideal.Quotient.mk I p.2

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (I : Ideal R),
    I ≠ ⊥ → I ≠ ⊤ →
    ∀ p : R × R,
      p ∈ amalgamatedDupSet R I ↔
        ∃ x : R,
          (Ideal.Quotient.mk I x, Ideal.Quotient.mk I x) =
            (amalgamatedDupV R I p, amalgamatedDupW R I p)

end Audit.A3549s16
