import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s4

noncomputable def claim_1 : Prop :=
  ∀ (n t : ℕ), 10 ^ 60 ≤ n → 1 ≤ t →
    let a : ℝ :=
      (1 / 3 : ℝ) * Finset.sum (Finset.Icc 1 t) (fun i : ℕ => Real.sqrt ((n : ℝ) / (i : ℝ)))
    let b : ℝ :=
      (Real.sqrt (n : ℝ) / 3) *
        ((1 : ℝ) + Finset.sum (Finset.Icc 2 t) (fun i : ℕ => (1 : ℝ) / Real.sqrt (i : ℝ)))
    let c : ℝ :=
      (Real.sqrt (n : ℝ) / 3) *
        ((1 : ℝ) + ∫ x in (1 : ℝ)..(t : ℝ), (1 : ℝ) / Real.sqrt x)
    let d : ℝ :=
      (Real.sqrt (n : ℝ) / 3) * ((1 : ℝ) + 2 * (Real.sqrt (t : ℝ) - 1))
    let e : ℝ :=
      (2 : ℝ) * Real.sqrt ((n : ℝ) * (t : ℝ)) / 3
    a = b ∧ b ≤ c ∧ c = d ∧ d ≤ e

end Audit.A2924s4
