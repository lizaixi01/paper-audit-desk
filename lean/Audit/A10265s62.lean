import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s62

open scoped BigOperators

noncomputable def hessianDiag (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  (1 / τ) * a ^ (2 * N_l - 4)

noncomputable def hessianOffDiag (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  (2 / τ) * a ^ (2 * N_l - 4) - (s / τ) * a ^ (N_l - 3)

noncomputable def HessianEntry (N_l : ℕ) (s τ a : ℝ) (i j : Fin (N_l - 1)) : ℝ :=
  if i = j then hessianDiag N_l s τ a else hessianOffDiag N_l s τ a

noncomputable def quadraticForm (N_l : ℕ) (s τ a : ℝ) (x : Fin (N_l - 1) → ℝ) : ℝ :=
  ∑ i : Fin (N_l - 1), ∑ j : Fin (N_l - 1),
    x i * HessianEntry N_l s τ a i j * x j

noncomputable def HessianPositiveDefinite (N_l : ℕ) (s τ a : ℝ) : Prop :=
  ∀ x : Fin (N_l - 1) → ℝ, x ≠ 0 → 0 < quadraticForm N_l s τ a x

noncomputable def HessianNotPositiveDefinite (N_l : ℕ) (s τ a : ℝ) : Prop :=
  ¬ HessianPositiveDefinite N_l s τ a

noncomputable def scalarF (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  -((1 / τ) * (s - a ^ (N_l - 1)) * a ^ (N_l - 2))

noncomputable def principalEigenvalue (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  ((2 * (N_l : ℝ) - 3) / τ) * a ^ (2 * N_l - 4)
    - ((((N_l : ℝ) - 2) * s) / τ) * a ^ (N_l - 3)

noncomputable def newtonStep (N_l : ℕ) (s τ a : ℝ) : ℝ :=
  a - scalarF N_l s τ a / principalEigenvalue N_l s τ a

noncomputable def newtonSeq (N_l : ℕ) (s τ a : ℝ) : ℕ → ℝ
  | 0 => a
  | t + 1 => newtonStep N_l s τ (newtonSeq N_l s τ a t)

noncomputable def positiveOptimum (N_l : ℕ) (s : ℝ) : ℝ :=
  Real.rpow s (1 / (((N_l - 1 : ℕ) : ℝ)))

noncomputable def inNewtonBasin (N_l : ℕ) (s τ a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ,
    ∀ t : ℕ, T ≤ t →
      |newtonSeq N_l s τ a t - positiveOptimum N_l s| < ε

noncomputable def claim_1 : Prop :=
  ∀ (N_l : ℕ) (s τ : ℝ),
    3 ≤ N_l → 0 < s → 0 < τ →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ a : ℝ, 0 < a → a < δ →
          HessianNotPositiveDefinite N_l s τ a ∧
            ¬ inNewtonBasin N_l s τ a

end Audit.A10265s62
