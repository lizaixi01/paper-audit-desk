import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s8

def RplusE (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) :
    Subring (FractionRing R) :=
  Subring.closure
    {z : FractionRing R | ∃ r : R, ∃ e ∈ E, z = algebraMap R (FractionRing R) r + e}

def RplusEmod (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) :
    Submodule R (FractionRing R) :=
  Submodule.span R
    {z : FractionRing R | ∃ r : R, ∃ e ∈ E, z = algebraMap R (FractionRing R) r + e}

def RjoinE (R : Type) [CommRing R] (E : Submodule R (FractionRing R)) :
    Subring (R × FractionRing R) :=
  Subring.closure
    {z : R × FractionRing R | ∃ r : R, ∃ e ∈ E,
      z = (r, algebraMap R (FractionRing R) r + e)}

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R)),
    (∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) →
    (∃ d ∈ nonZeroDivisors R,
      ∀ e ∈ E, ∃ r : R,
        algebraMap R (FractionRing R) d * e = algebraMap R (FractionRing R) r) →
    List.TFAE
      [IsNoetherianRing R,
       IsNoetherian R (RplusEmod R E),
       IsNoetherianRing (R × ↥(RplusE R E)),
       IsNoetherianRing ↥(RjoinE R E)]

end Audit.A3549s8
