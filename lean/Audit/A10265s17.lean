import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s17

noncomputable def energy (τ s a b : ℝ) : ℝ :=
  (1 / (2 * τ)) * (s - a * b) ^ 2

noncomputable def scale_b (l b : ℝ) : ℝ :=
  b / l

def mode_difference (a b : ℝ) : ℝ :=
  a ^ 2 - b ^ 2

def scalar_ode (τ s a b da db : ℝ) : Prop :=
  τ * da = b * (s - a * b) ∧ τ * db = a * (s - a * b)

def scaling_symmetry : Prop :=
  ∀ (τ s : ℝ), 0 < τ → 0 ≤ s → ∀ (l : ℝ), l ≠ 0 → ∀ (a b : ℝ),
    energy τ s (l * a) (scale_b l b) = energy τ s a b

def conserved_difference_along_dynamics : Prop :=
  ∀ (τ s : ℝ), 0 < τ → 0 ≤ s →
  ∀ (a b da db : ℝ → ℝ),
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt a (da t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt b (db t) (Set.Ici (0 : ℝ)) t ∧
      scalar_ode τ s (a t) (b t) (da t) (db t)) →
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun u : ℝ => mode_difference (a u) (b u)) 0
        (Set.Ici (0 : ℝ)) t) ∧
    (∀ t1 t2 : ℝ, 0 ≤ t1 → 0 ≤ t2 →
      mode_difference (a t1) (b t1) = mode_difference (a t2) (b t2))

def claim_1 : Prop :=
  scaling_symmetry ∧ conserved_difference_along_dynamics

end Audit.A10265s17
