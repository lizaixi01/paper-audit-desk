import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10728s1

open scoped Matrix

-- Theorem 1, for each fixed realization W with perfect channel information.
-- p g k is the diagonal entry for user k of group g in the dual MAC.
def claim_1 : Prop :=
  ∀ (M G : ℕ) (r K : Fin G → ℕ) (P : ℝ)
    (U : (g : Fin G) → Matrix (Fin M) (Fin (r g)) ℂ)
    (eig : (g : Fin G) → Fin (r g) → ℝ)
    (W : (g : Fin G) → Matrix (Fin (r g)) (Fin (K g)) ℂ),
    0 < M → 0 < G → (∀ g, 0 < K g) → 0 ≤ P →
    (∀ g i, 0 < eig g i) →
    (∑ g, r g) ≤ M →
    (∀ g, (U g)ᴴ * U g = 1) →
    (∀ g h, g ≠ h → (U g)ᴴ * U h = 0) →
    let feasible := {p : (g : Fin G) → Fin (K g) → ℝ |
      (∀ g k, 0 ≤ p g k) ∧ (∑ g, ∑ k, p g k) ≤ P}
    let H := fun g => Matrix.diagonal (fun i => (Real.sqrt (eig g i) : ℂ)) * W g
    let A := fun (p : (g : Fin G) → Fin (K g) → ℝ) (g : Fin G) =>
      H g * Matrix.diagonal (fun k => (p g k : ℂ)) * (H g)ᴴ
    sSup ((fun p => Real.log ‖Matrix.det (1 + ∑ g, U g * A p g * (U g)ᴴ)‖) '' feasible) =
      sSup ((fun p => ∑ g, Real.log ‖Matrix.det (1 + A p g)‖) '' feasible)

end Audit.A10728s1
