import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s14

open scoped BigOperators

noncomputable def dualF (n : ℕ) (τ : ℝ) (a : Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  τ * (∑ i : Fin n, Real.exp (w i / τ) * a i) - (∑ i : Fin n, a i)

noncomputable def dualG (n : ℕ) (τ : ℝ) (b : Fin n → ℝ) (w : Fin n → ℝ) : ℝ :=
  τ * (∑ j : Fin n, Real.exp (w j / τ) * b j) - (∑ j : Fin n, b j)

noncomputable def dualObjective (n : ℕ) (η τ : ℝ) (a b : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  - dualF n τ a (fun i => -u i)
    - dualG n τ b (fun j => -v j)
    - η * (∑ i : Fin n, ∑ j : Fin n,
        Real.exp ((u i + v j - C i j) / η))

noncomputable def h (n : ℕ) (η τ : ℝ) (a b : Fin n → ℝ)
    (C : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, ∑ j : Fin n,
      Real.exp ((u i + v j - C i j) / η))
    + τ * (∑ i : Fin n, Real.exp ((-u i) / τ) * a i)
    + τ * (∑ j : Fin n, Real.exp ((-v j) / τ) * b j)

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ η : ℝ),
    (∀ (i : Fin n), 0 ≤ a i) →
    (∀ (i : Fin n), 0 ≤ b i) →
    0 < (∑ i : Fin n, a i) →
    0 < (∑ i : Fin n, b i) →
    (∀ (i j : Fin n), 0 ≤ C i j) →
    0 < τ →
    0 < η →
    ∀ (u v : Fin n → ℝ),
      (∀ (u' v' : Fin n → ℝ),
        dualObjective n η τ a b C u' v' ≤ dualObjective n η τ a b C u v) ↔
      (∀ (u' v' : Fin n → ℝ),
        h n η τ a b C u v ≤ h n η τ a b C u' v')

end Audit.A2710s14
