import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7274

noncomputable def halfSpace (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ (x - b) (a - b) ≤ 0}

def IsProjection (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (C : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  y ∈ C ∧ ∀ z ∈ C, ‖y - x‖ ≤ ‖z - x‖

def HgzIterates (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℕ,
    z t = x t - (if 0 < g (x t) then g (x t) / ‖gradient g (x t)‖ ^ 2 else 0) • gradient g (x t) ∧
    IsProjection n (x 0) (halfSpace n (x 0) (x t) ∩ halfSpace n (x t) (z t)) (x (t + 1))

noncomputable def rho (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (xhat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-1 / g xhat) * ⨆ t : ℕ, ‖gradient g (x t)‖ * ‖x t - xhat‖

def claim_1 : Prop :=
  ∀ (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ),
    ConvexOn ℝ Set.univ g → Differentiable ℝ g →
    ∀ (xhat : EuclideanSpace ℝ (Fin n)), g xhat ≤ 0 → g xhat < 0 →
    ∀ (x z : ℕ → EuclideanSpace ℝ (Fin n)) (xstar : EuclideanSpace ℝ (Fin n)),
      HgzIterates n g x z →
      IsProjection n (x 0) {p | g p ≤ 0} xstar →
      BddAbove (Set.range fun t : ℕ => ‖gradient g (x t)‖ * ‖x t - xhat‖) ∧
      ∀ t : ℕ,
        ‖xstar - x 0‖ ^ 2 - ‖x t - x 0‖ ^ 2 ≤ max (8 * (rho n g x xhat) ^ 2) 2 * ‖x 0 - xstar‖ ^ 2 / ((t : ℝ) + 2) ∧
        ‖x t - xstar‖ ≤ max (2 * Real.sqrt 2 * (rho n g x xhat)) (Real.sqrt 2) * ‖x 0 - xstar‖ / Real.sqrt ((t : ℝ) + 2)

end Audit.A7274
