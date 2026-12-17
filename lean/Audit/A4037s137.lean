import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s137

open Polynomial

-- Eq. (13). In the sum indexed by i=0,...,n-2 the exponent j is i+1.
noncomputable def dag137 {K : Type} [Field K] (n : ℕ) (κ : K) (g : Polynomial K) :=
  C (κ * (g.coeff 0)^2) +
    ∑ i ∈ Finset.range (n-1), C ((g.coeff (n-(i+1)))^2) * X^(i+1)

-- In the quotient, X inverse is κ inverse times X^(n-1).
-- Conjugation of the Laurent polynomial acts on its coefficients.
noncomputable def rev137 {K : Type} [Field K] (n : ℕ) (κ : K) (g : Polynomial K) :=
  ∑ j ∈ Finset.range n, C ((g.coeff j)^2) * (C κ⁻¹ * X^(n-1))^j

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 4 →
    ∀ (n : ℕ), 0 < n → n % 2 = 1 → ∀ (κ : K), κ ≠ 0 →
    ∀ g : Polynomial K, g.Monic → g.natDegree < n → g ∣ X^n - C κ →
      X^n - C κ ∣ dag137 n κ g - rev137 n κ g

end Audit.A4037s137
