import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s54

noncomputable def tau (lam : ℝ) : ℝ :=
  1 / lam

noncomputable def energy (N_l : ℕ) (lam s : ℝ) (a : Fin (N_l - 1) → ℝ) : ℝ :=
  ((1 : ℝ) / (2 * tau lam)) * (s - (∏ k : Fin (N_l - 1), a k))

def claim_1 : Prop :=
  ∀ (N_l : ℕ), 2 ≤ N_l →
    ∀ (lam : ℝ), 0 < lam →
      ∀ (s : ℝ), 0 ≤ s →
        ∀ (a : Fin (N_l - 1) → ℝ) (i : Fin (N_l - 1)),
          deriv (fun x : ℝ => energy N_l lam s (fun j => if j = i then x else a j)) (a i) =
            -((1 : ℝ) / tau lam) * (s - (∏ k : Fin (N_l - 1), a k)) *
              (∏ k ∈ Finset.erase Finset.univ i, a k)

end Audit.A10265s54
