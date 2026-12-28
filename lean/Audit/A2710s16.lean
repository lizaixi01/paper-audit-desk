import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s16

noncomputable def dualObjective {n : ℕ} (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (η τ : ℝ) (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, ∑ j : Fin n, Real.exp ((u i + v j - C i j) / η))
    + τ * (∑ i : Fin n, Real.exp (-(u i) / τ) * A i)
    + τ * (∑ j : Fin n, Real.exp (-(v j) / τ) * B j)

noncomputable def sinkhornPlan {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => Real.exp (u i / η) * Real.exp (-(C i j) / η) * Real.exp (v j / η)

noncomputable def rowMargin {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, sinkhornPlan η C u v i j

noncomputable def colMargin {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, sinkhornPlan η C u v i j

def IsMinimizer {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ y : Fin n → ℝ, f x ≤ f y

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ),
    (∀ i : Fin n, 0 < A i) →
    (∀ j : Fin n, 0 < B j) →
    (0 < (∑ i : Fin n, A i)) →
    (0 < (∑ j : Fin n, B j)) →
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ C i j) →
    ∀ (τ η : ℝ), 0 < τ → 0 < η →
    ∀ (u v : ℕ → Fin n → ℝ) (k : ℕ),
      ((Even k →
        IsMinimizer (fun w : Fin n → ℝ => dualObjective A B C η τ w (v k)) (u (k + 1)) →
        ∀ i : Fin n,
          Real.exp (u (k + 1) i / η) *
            (∑ j : Fin n, Real.exp ((v k j - C i j) / η)) =
            Real.exp (-(u (k + 1) i) / τ) * A i ∧
          Real.exp (u (k + 1) i / η) * rowMargin η C (u k) (v k) i =
            Real.exp (u k i / η) * Real.exp (-(u (k + 1) i) / τ) * A i) ∧
      (Odd k →
        IsMinimizer (fun w : Fin n → ℝ => dualObjective A B C η τ (u k) w) (v (k + 1)) →
        ∀ j : Fin n,
          Real.exp (v (k + 1) j / η) * colMargin η C (u k) (v k) j =
            Real.exp (v k j / η) * Real.exp (-(v (k + 1) j) / τ) * B j))

end Audit.A2710s16
