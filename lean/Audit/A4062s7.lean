import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Cast.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4062s7

open scoped Classical

/-- Entry `cΔ_F(a, b)` of the c-difference distribution table for `x ↦ x ^ d` on `K`. -/
noncomputable def cDelta {K : Type} [Field K] [Fintype K] (d : ℕ) (c a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => (x + a) ^ d - c * x ^ d = b)).card

/-- Multiplicity `cω_i = |{b ∈ K : cΔ_F(1, b) = i}|` in the c-differential spectrum of `x ↦ x ^ d`. -/
noncomputable def cOmega {K : Type} [Field K] [Fintype K] (d : ℕ) (c : K) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => cDelta d c 1 b = i)).card

/-- Theorem 2.4 (i) of arXiv:2210.12249v1:
For a prime `p` with `p ≡ 3 (mod 8)` or `p ≡ 7 (mod 8)`, a positive even integer `n`,
a finite field `K` of cardinality `p ^ n`, and a square root `c ∈ K` of `-1`,
the c-differential spectrum of `x ↦ x ^ ((p ^ n + 1) / 2)` on `K` is given by
`cω_0 = (p ^ n + 2 * (-p) ^ (n / 2) + 5) / 8`,
`cω_1 = (3 * p ^ n - 2 * (-p) ^ (n / 2) - 5) / 4`,
`cω_2 = (p ^ n + 2 * (-p) ^ (n / 2) + 5) / 8`,
and `cω_i = 0` for all `i ≥ 3` (which implies the map is APcN). -/
def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 0 < n → Even n → (p % 8 = 3 ∨ p % 8 = 7) →
    ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ n →
      ∀ c : K, c ^ 2 = -1 →
        let d := (p ^ n + 1) / 2
        (cOmega d c 0 : ℚ) = ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
        (cOmega d c 1 : ℚ) = (3 * (p : ℚ) ^ n - 2 * (-(p : ℚ)) ^ (n / 2) - 5) / 4 ∧
        (cOmega d c 2 : ℚ) = ((p : ℚ) ^ n + 2 * (-(p : ℚ)) ^ (n / 2) + 5) / 8 ∧
        (∀ i : ℕ, 3 ≤ i → cOmega d c i = 0)

end Audit.A4062s7
