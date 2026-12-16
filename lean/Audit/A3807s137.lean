import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s137

noncomputable instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

noncomputable def GF4 : Type := GaloisField 2 2

noncomputable instance : CommRing GF4 := inferInstanceAs (CommRing (GaloisField 2 2))

noncomputable def gf4Conj (x : GF4) : GF4 := x ^ 2

noncomputable def gDagger (n : ℕ) (kappa : GF4) (g : Polynomial GF4) : Polynomial GF4 :=
  Polynomial.C (kappa * gf4Conj (g.coeff 0)) +
    ∑ j ∈ Finset.Icc 1 (n - 1),
      Polynomial.C (gf4Conj (g.coeff (n - j))) * Polynomial.X ^ j

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (kappa : GF4) (g : Polynomial GF4),
    Odd n →
    kappa ^ 3 = 1 →
    g.natDegree < n →
    ∃ h : Polynomial GF4,
      gDagger n kappa g -
          (∑ j ∈ Finset.range n,
            Polynomial.C (gf4Conj (g.coeff j)) * Polynomial.X ^ (n - j)) =
        h * (Polynomial.X ^ n - Polynomial.C kappa)

end Audit.A3807s137
