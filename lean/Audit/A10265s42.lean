import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s42

def claim_1 : Prop :=
  ∀ (N : ℕ) (phi : ℝ → ℝ),
    0 < N →
    (∀ x : ℝ, phi (-x) = -phi x) →
    (∃ Lp : ℝ, Filter.Tendsto phi Filter.atTop (nhds Lp)) →
    (∃ Lm : ℝ, Filter.Tendsto phi Filter.atBot (nhds Lm)) →
    ∃ (g_c : ℝ) (q_inf : ℝ → ℝ),
      ∀ (g : ℝ) (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (x : ℕ → Fin N → ℝ),
        (∀ l : ℕ, (W l).transpose * W l = 1 ∧ W l * (W l).transpose = 1) →
        (∀ l : ℕ, ∀ i : Fin N, x (l + 1) i = ∑ j : Fin N, g * W l i j * phi (x l j)) →
        let q : ℕ → ℝ := fun l => (1 / (N : ℝ)) * ∑ i : Fin N, (x l i) ^ 2
        (g < g_c → Filter.Tendsto q Filter.atTop (nhds 0)) ∧
        (g > g_c → 0 < q_inf g ∧ Filter.Tendsto q Filter.atTop (nhds (q_inf g)))

end Audit.A10265s42
