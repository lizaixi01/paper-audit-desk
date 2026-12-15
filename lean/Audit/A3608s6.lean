import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s6

noncomputable def Ru_val (q s : ℕ) : ℝ := (q : ℝ) * (1 - (s : ℝ) / (q : ℝ))

noncomputable def p_val (n s q : ℕ) : ℝ :=
  ((s : ℝ) - (q : ℝ) / (n : ℝ)) / ((q : ℝ) - (q : ℝ) / (n : ℝ))

noncomputable def Rc_val (n s q : ℕ) : ℝ :=
  (q : ℝ) / ((n : ℝ) * p_val n s q) ^ 2 *
    ((1 - p_val n s q) ^ (n + 1) +
      ((n : ℝ) - 1) * p_val n s q * (1 - p_val n s q) -
      (1 - p_val n s q) ^ 2)

def claim_1 : Prop :=
  ∀ (N S Q : ℕ → ℕ) (c : ℝ),
    0 < c →
    (∀ k : ℕ, 0 < N k ∧ (Q k : ℝ) / (N k : ℝ) ≤ (S k : ℝ) ∧ (S k : ℝ) ≤ (Q k : ℝ)) →
    Filter.Tendsto (fun k : ℕ => N k) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k : ℕ => S k) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k : ℕ => Q k) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k : ℕ => (S k : ℝ) / (Q k : ℝ)) Filter.atTop (nhds c) →
    Filter.Tendsto (fun k : ℕ => (N k : ℝ) / (Q k : ℝ)) Filter.atTop (nhds 0) →
    Filter.Tendsto
      (fun k : ℕ =>
        Rc_val (N k) (S k) (Q k) /
          (Ru_val (Q k) (S k) / ((N k : ℝ) * ((S k : ℝ) / (Q k : ℝ)))))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun k : ℕ =>
        (Ru_val (Q k) (S k) / Rc_val (N k) (S k) (Q k)) / (N k : ℝ))
      Filter.atTop (nhds c)

end Audit.A3608s6
