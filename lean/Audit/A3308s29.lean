import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s29

noncomputable def rowSum (m n : ℕ) (L : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, L i j

noncomputable def columnSum (m n : ℕ) (L : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, L i j

noncomputable def expandedTerm
    (m n : ℕ) (L : Fin m → Fin n → ℝ)
    (alpha : Fin m → ℝ) (beta : Fin n → ℝ) (rho : ℝ) (i0 : Fin m) (t : ℝ) : ℝ :=
  ((m : ℝ) + (n : ℝ) - (m : ℝ) * (n : ℝ) * rho) / 2 * Real.log (2 * Real.pi)
    + 1 / 2 * Real.log
        ((∏ i : Fin m, alpha i) * (∏ j : Fin n, beta j)
          / (∏ j : Fin n, ∏ j : Fin n, L i0 j ^ rho))
    + (((m : ℝ) + (n : ℝ) - (m : ℝ) * (n : ℝ) * rho) / 2 * Real.log t
      + t * Real.log
          ((∏ i : Fin m, alpha i ^ alpha i)
            * (∏ j : Fin n, beta j ^ beta j)
            / (∏ j : Fin n, ∏ j : Fin n, L i0 j ^ (L i0 j)) ^ rho)
      + t * (Real.log t - 1) * (2 - rho)
        * (∑ i : Fin m, ∑ j : Fin n, L i j))

def claim_1 : Prop :=
  ∀ (m n : ℕ), m > 0 → n > 0 →
    ∀ L : Fin m → Fin n → ℝ,
      (∀ i : Fin m, ∀ j : Fin n, 0 < L i j) →
      ∀ alpha : Fin m → ℝ,
        (∀ i : Fin m, alpha i = rowSum m n L i) →
        ∀ beta : Fin n → ℝ,
          (∀ j : Fin n, beta j = columnSum m n L j) →
          ∀ rho : ℝ, rho < 2 →
            ∀ i0 : Fin m,
              Filter.Tendsto (expandedTerm m n L alpha beta rho i0) Filter.atTop Filter.atTop

end Audit.A3308s29
