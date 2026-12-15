import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s137

open Polynomial

/-- The map † of Equation (13): if g(x) = ∑_{j=0}^{n-1} g_j x^j, then
g†(x) = κ * conj(g_0) + ∑_{j=1}^{n-1} conj(g_{n-j}) x^j. -/
noncomputable def dagger {F : Type} [CommRing F] (c : F →+* F) (κ : F) (n : ℕ)
    (g : F[X]) : F[X] :=
  C (κ * c (g.coeff 0)) + ∑ j ∈ Finset.Ico 1 n, C (c (g.coeff (n - j))) * X ^ j

def claim_1 : Prop :=
  ∀ (F : Type) [CommRing F] (c : F →+* F),
    (∀ a : F, c (c a) = a) →
    ∀ n : ℕ, Odd n →
    ∀ κ : F, κ ^ 3 = 1 → IsUnit κ →
    ∀ g : F[X], (∀ j : ℕ, n ≤ j → g.coeff j = 0) →
      let I : Ideal F[X] := Ideal.span {X ^ n - C κ}
      let q : F[X] →+* (F[X] ⧸ I) := Ideal.Quotient.mk I
      q (dagger c κ n g)
        = ∑ j ∈ Finset.range n, q (C (c (g.coeff j))) * Ring.inverse (q X) ^ j

end Audit.A3807s137
