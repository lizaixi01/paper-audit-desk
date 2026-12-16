import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4421s6

open Filter

def starSize (n r : ℕ) : ℝ := ↑((n-1).choose (r-1))
def away (n r : ℕ) : ℝ := ↑((n-r-1).choose (r-1))

def claim_1 : Prop :=
  ∀ r : ℕ → ℕ, (∀ᶠ n in atTop, 0 < r n) →
    let gap := fun n => starSize n (r n) - away n (r n)
    (Asymptotics.IsLittleO atTop (fun n => (r n : ℝ)) (fun n => (n : ℝ) ^ (1/2 : ℝ)) →
      Asymptotics.IsLittleO atTop gap (fun n => starSize n (r n))) ∧
    (Asymptotics.IsLittleO atTop (fun n => (r n : ℝ)) (fun n => (n : ℝ) ^ (1/3 : ℝ)) →
      Asymptotics.IsLittleO atTop gap (fun n => starSize n (r n) / r n))

end Audit.A4421s6
