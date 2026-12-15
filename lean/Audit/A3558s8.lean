import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s8

noncomputable def C3 (beta rho0 rhoC Bf0 G D : ℝ) : ℝ :=
  (2 * rho0 + 2 * beta * rhoC) * (4 * (Bf0 + G) + (Real.pi ^ 2) * D / 3)

noncomputable def claim_1 : Prop :=
  ∀ (d m n : ℕ) (rho0 rhoC Bf0 G D beta : ℝ)
    (gamma epshat : ℕ → ℝ) (S F : ℕ → ℝ) (R : ℕ → ℕ)
    (h_stochastic h_nonconvex h_feasible : Prop),
    h_stochastic → h_nonconvex → h_feasible →
    0 < beta →
    (∀ k : ℕ, gamma k = 2 * (rho0 + beta * rhoC)) →
    (∀ k : ℕ, epshat k = 1 / ((k : ℝ) + 1) ^ 2) →
    (∀ K : ℕ, 1 ≤ K → R K ∈ Finset.Icc 1 K) →
    (∀ K : ℕ, 1 ≤ K →
      (∀ l : ℕ, l ∈ Finset.Icc 1 K →
        max (S (R K)) (F (R K)) ≤ max (S l) (F l))) →
    ∀ K : ℕ, 1 ≤ K →
      max (S (R K)) (F (R K)) ≤
        (Real.pi ^ 2) / (6 * (K : ℝ)) +
        Real.sqrt (C3 beta rho0 rhoC Bf0 G D) / Real.sqrt (K : ℝ) +
        Real.sqrt ((4 * (Bf0 + G) + (Real.pi ^ 2) * D / 3) / beta)

end Audit.A3558s8
