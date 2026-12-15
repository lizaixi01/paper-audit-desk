import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s137

noncomputable def gDagger (n : ℕ) (κ : ZMod 4) (g : Polynomial (ZMod 4)) : Polynomial (ZMod 4) :=
  Polynomial.C (κ * (g.coeff 0 ^ 2)) +
  Finset.sum (Finset.Icc 1 (n - 1)) (fun j => Polynomial.C (g.coeff (n - j) ^ 2) * Polynomial.X ^ j)

noncomputable def gRecipConj (n : ℕ) (g : Polynomial (ZMod 4)) : Polynomial (ZMod 4) :=
  Finset.sum (Finset.range n) (fun j => Polynomial.C (g.coeff j ^ 2) * Polynomial.X ^ (n - j))

def claim_1 : Prop :=
  ∀ (n : ℕ) (κ : ZMod 4) (g : Polynomial (ZMod 4)),
    Odd n →
    (κ = 1 ∨ κ = 2 ∨ κ = 3) →
    g ∣ (Polynomial.X ^ n - Polynomial.C κ) →
    g.natDegree < n →
    (Polynomial.X ^ n - Polynomial.C κ) ∣ (gDagger n κ g * Polynomial.X - gRecipConj n g)

end Audit.A3807s137
