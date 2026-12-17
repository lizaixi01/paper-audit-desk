import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028s15

private noncomputable def alpha {m n : ℕ} (lam : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, lam i j

private noncomputable def beta {m n : ℕ} (lam : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, lam i j

private noncomputable def gammaRatio (m n : ℕ) (lam : Fin m → Fin n → ℝ) (ρ t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + alpha lam i * t)) *
    (∏ j : Fin n, Real.Gamma (1 + beta lam j * t))) /
  (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ ρ

/-- Theorem 4.1 (4) of arXiv:1911.05883:
When ρ = 2, f_{m,n;λ,α,β;2}(t) is increasing, logarithmically convex, and maps (0, ∞) onto
the open interval (1, ∞). -/
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (lam : Fin m → Fin n → ℝ), (∀ i j, 0 < lam i j) →
    let f : ℝ → ℝ := fun t => gammaRatio m n lam 2 t
    MonotoneOn f (Set.Ioi 0) ∧
    ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (f t)) ∧
    f '' Set.Ioi 0 = Set.Ioi 1

end Audit.A4028s15
