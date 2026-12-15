import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s60

def FourierCongr (m : ℕ) (F G : ℕ → ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, F n - G n = (z : ℚ)

def HeadCongr (m : ℕ) (x y : ℤ) : Prop :=
  ∃ z : ℤ, x - y = m * z

def claim_1 : Prop :=
  ∀ (H : ℕ → ℕ → ℤ) (f3A f3B E2three : ℕ → ℚ),
    (∀ n : ℕ,
      (FourierCongr 3 f3B (fun n => 2 * E2three n) ∧
       FourierCongr 27 (fun n => 4 * f3A n - 12 * f3B n)
         (fun n => 9 * E2three n)) ↔
      (HeadCongr 3 (H n 0) (H n 1) ∧
       HeadCongr 27 (H n 2) (3 * H n 1 - 2 * H n 0)))

end Audit.A2892s60
