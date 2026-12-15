import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s15

def claim_1 : Prop :=
  ∀ (delta : ℕ) (hdelta : 1 ≤ delta)
    (n : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (d1 : Fin delta → ℕ)
    (hd1 : ∀ i, 1 ≤ d1 i ∧ d1 i ≤ delta)
    (d2 : Fin n → ℕ)
    (hd2 : ∀ i, 1 ≤ d2 i ∧ d2 i ≤ delta)
    (f : Fin n → ℕ)
    (hf : ∀ i, f i < d2 i),
    (∏ i : Fin delta, ((d1 i : ℝ) * lam + 1) ^ (1 / (d1 i : ℝ))) +
        lam * ∏ i : Fin n,
          (((f i : ℝ) + 1) * lam + 1) ^ (1 / ((f i : ℝ) + 1)) /
            (((d2 i : ℝ) + 1) * lam + 1) ^ (1 / ((d2 i : ℝ) + 1))
      ≥ ((delta + 1 : ℝ) * lam + 1) ^ (1 / (delta + 1 : ℝ)) *
          ∏ i : Fin delta, ((d1 i : ℝ) * lam + 1) ^ (1 / (d1 i : ℝ))

end Audit.A3761s15
