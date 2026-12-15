import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s10

open Real Set

/-- The right-hand side of the convergence bound of Theorem 4 (eq. (36)),
evaluated at K, with constants as in the paper. -/
noncomputable def ipppBound (β ν ρ₀ ρc C₂ Bf0 M : ℝ) (K : ℝ) : ℝ :=
  (1 / K) * (4 / β + 4 / (ν * β ^ 2) + 9 / (2 * ν ^ 2 * β ^ 3)
      + 6 * C₂ * (ρ₀ / β + ρc) / ν ^ 2)
  + (Real.sqrt (2 * ρ₀ * C₂) / Real.sqrt K) * (1 + 1 / (ν * β))
  + (1 / K ^ ((1 : ℝ) / 3))
      * ((1 + 1 / (ν * β)) * Real.sqrt (2 * β * ρc * C₂)
        + (3 * Bf0 + 3 * M) / (2 * ν * β)
        + 9 * (Bf0 + M) ^ 2 / (2 * ν ^ 2 * β))

noncomputable def claim_1 : Prop :=
  ∀ (ε β ν ρ₀ ρc C₂ Bf0 M S F C : ℝ),
    0 < ε → 0 < β → 0 < ν → 0 < ρ₀ → 0 ≤ ρc → 0 < C₂ →
    0 ≤ Bf0 → 0 ≤ M → 0 ≤ S → 0 ≤ F → 0 ≤ C →
    let K₃ : ℝ := (3 / ε) * (4 / β + 4 / (ν * β ^ 2) + 9 / (2 * ν ^ 2 * β ^ 3)
        + 6 * C₂ * (ρ₀ / β + ρc) / ν ^ 2)
    let K₄ : ℝ := (18 * ρ₀ * C₂ / ε ^ 2) * (1 + 1 / (ν * β)) ^ 2
    let K₅ : ℝ := (27 / ε ^ 3)
        * ((1 + 1 / (ν * β)) * Real.sqrt (2 * β * ρc * C₂)
            + (3 * Bf0 + 3 * M) / (2 * ν * β)
            + 9 * (Bf0 + M) ^ 2 / (2 * ν ^ 2 * β)) ^ 3
    let K : ℝ := ⌈max K₃ (max K₄ K₅)⌉
    1 ≤ K →
    -- the bound of Theorem 4 at the chosen K is at most ε
    ipppBound β ν ρ₀ ρc C₂ Bf0 M K ≤ ε ∧
    -- hence the stationarity measures of the returned iterate satisfy
    (∀ s f c : ℝ, 0 ≤ s → 0 ≤ f → 0 ≤ c →
        max s (max f c) ≤ ipppBound β ν ρ₀ ρc C₂ Bf0 M K →
        max s (max f c) ≤ ε) ∧
    max S (max F C) ≤ ipppBound β ν ρ₀ ρc C₂ Bf0 M K →
    max S (max F C) ≤ ε

end Audit.A3558s10
