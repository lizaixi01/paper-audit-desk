import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s137

open Polynomial Finset

abbrev GF4 := GaloisField 2 2

noncomputable def printedDag (n : ℕ) (κ : GF4) (g : Polynomial GF4) : Polynomial GF4 :=
  C (κ*(g.coeff 0)^2) + ∑ j ∈ Ico 1 n, C ((g.coeff (n-j))^2)*X^j

noncomputable def reciprocalResidue (n : ℕ) (κ : GF4) (g : Polynomial GF4) : Polynomial GF4 :=
  C ((g.coeff 0)^2) + ∑ j ∈ Ico 1 n, C (κ⁻¹*(g.coeff (n-j))^2)*X^j

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, Odd n → ∀ κ : GF4, κ ≠ 0 →
    ∀ g : Polynomial GF4, g ∣ X^n-C κ → g.natDegree < n →
      ∃ t : Polynomial GF4, printedDag n κ g = (X^n-C κ)*t + reciprocalResidue n κ g

end Audit.A3807s137
