import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s11

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (lam : Fin m → Fin n → ℝ), (∀ i j, 0 < lam i j) →
    ∀ (ρ : ℝ),
      let α : Fin m → ℝ := fun i => ∑ j : Fin n, lam i j
      let β : Fin n → ℝ := fun j => ∑ i : Fin m, lam i j
      let f : ℝ → ℝ := fun t =>
        ((∏ i : Fin m, Real.Gamma (1 + α i * t)) *
          (∏ j : Fin n, Real.Gamma (1 + β j * t))) /
          (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ ρ
      Filter.Tendsto
        (fun t : ℝ => deriv (deriv (fun s : ℝ => Real.log (f s))) t)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (0 : ℝ))

end Audit.A3308s11
