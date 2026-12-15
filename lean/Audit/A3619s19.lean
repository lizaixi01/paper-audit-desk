import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3619s19

/-- The vector `p` is the projection of `x` on the set `X`, i.e. `p ∈ X` and
`p` minimizes the distance to `x` among all points of `X`. -/
def IsProjection {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x p : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ X ∧ ∀ y ∈ X, ‖x - p‖ ≤ ‖x - y‖

/-- Proposition 3 (convergence rate for constant uniform weights). -/
def claim_1 : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m) (n : ℕ),
    let E := EuclideanSpace ℝ (Fin n)
    ∀ (X : Fin m → Set E),
      -- each constraint set is nonempty, closed and convex
      (∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) →
      -- Interior Point assumption (Assumption 1): there exist x̄ ∈ int(∩ X_i)
      -- and δ > 0 with {z | ‖z - x̄‖ ≤ δ} ⊆ ∩ X_i
      ∀ (xbar : E) (δ : ℝ) (hδ : 0 < δ),
        (∀ z : E, ‖z - xbar‖ ≤ δ → ∀ i, z ∈ X i) →
        -- agent estimates
        ∀ (x : Fin m → ℕ → E),
          -- initial estimates lie in the constraint sets
          (∀ i, x i 0 ∈ X i) →
          -- projected consensus algorithm with constant uniform weights:
          -- x^i(k+1) = P_{X_i}[ (1/m) ∑_j x^j(k) ]
          (∀ (i : Fin m) (k : ℕ),
            IsProjection (X i) ((1 / m) • ∑ j, x j k) (x i (k + 1))) →
          -- there exists a common limit x̃ in the intersection set
          ∃ xtilde : E,
            (∀ i, xtilde ∈ X i) ∧
            (∀ i, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
              ‖x i k - xtilde‖ < ε) ∧
            -- and the geometric rate estimate holds, where
            -- R = (1/δ) ∑_i ‖x^i(0) - x̄‖
            let R : ℝ := (1 / δ) * ∑ i, ‖x i 0 - xbar‖
            ∀ k : ℕ,
              ∑ i, ‖x i k - xtilde‖ ^ 2 ≤
                (1 - 1 / (4 * R ^ 2)) ^ k * ∑ i, ‖x i 0 - xtilde‖ ^ 2

end Audit.A3619s19
