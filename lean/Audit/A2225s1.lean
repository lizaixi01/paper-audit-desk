import Mathlib

set_option autoImplicit false

namespace Audit.A2225s1

def claim_1 : Prop :=
  ∀ (s t : ℕ), 1 ≤ s → s ≤ t →
    ∀ (S E M : ℕ → ℕ),
      (∀ n : ℕ, (E n : ℝ) = (1 / 2) * (S n : ℝ) -
        (1 / 2) * ((s : ℝ) + (s : ℝ) * ((s : ℝ) - 1) * ((t : ℝ) - 1) + (t : ℝ)) * (M n : ℝ)) →
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (E n : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) →
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (M n : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) →
      (∀ n : ℕ, (S n : ℝ) = 2 * (E n : ℝ) +
        ((s : ℝ) + ((s : ℝ) - 1) * ((t : ℝ) - 1) + (t : ℝ)) * (M n : ℝ)) ∧
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (S n : ℝ))
        (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)))

end Audit.A2225s1
