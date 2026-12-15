import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3244s68

noncomputable def omegaC : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

noncomputable def lehmerEulerW : ℕ → ℂ := fun n =>
  iteratedDeriv n
    (fun t : ℂ => 3 / (Complex.exp t + Complex.exp (omegaC * t) + Complex.exp ((omegaC ^ 2) * t)))
    0

def claim_1 : Prop :=
  ∀ (α : ℕ) (n : ℕ), 1 ≤ α →
    lehmerEulerW n =
      ∑ k ∈ Finset.range (n + 1),
        (-(1 / 3 : ℂ)) ^ k *
          ((α + n).choose (n - k) : ℂ) *
          ((α + k - 1).choose k : ℂ) *
          (∑ i1 ∈ Finset.range (k + 1),
            ∑ i2 ∈ Finset.range (k + 1),
              ∑ i3 ∈ Finset.range (k + 1),
                if i1 + i2 + i3 = k then
                  ((Nat.factorial k : ℂ) /
                    ((Nat.factorial i1 : ℂ) * (Nat.factorial i2 : ℂ) * (Nat.factorial i3 : ℂ))) *
                    ((i1 : ℂ) + (i2 : ℂ) * omegaC + (i3 : ℂ) * (omegaC ^ 2)) ^ n
                else 0)

end Audit.A3244s68
