import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s17

def claim_1 : Prop :=
  ∀ (R : Type 0) [CommRing R] [IsLocalRing R],
    let T := Localization (nonZeroDivisors R);
    let M : Ideal R := IsLocalRing.maximalIdeal R;
    (∀ t : T, IsIntegral R t → t ∈ Set.range (algebraMap R T)) →
    ∃ RM : Subring (T × T),
      (RM : Set (T × T)) =
        {p : T × T | ∃ r : R, ∃ m ∈ M, p = (algebraMap R T r, algebraMap R T (r + m))} ∧
      (let ic : Set (T × T) :=
        {p : T × T | ∃ f : Polynomial (T × T),
          f.Monic ∧ (∀ n : ℕ, f.coeff n ∈ RM) ∧ f.eval p = 0};
       ic = {p : T × T | ∃ x y : R, p = (algebraMap R T x, algebraMap R T y)} ∧
       ∀ b ∈ ic, b ^ 2 ∈ RM → b ^ 3 ∈ RM → b ∈ RM)

end Audit.A3549s17
