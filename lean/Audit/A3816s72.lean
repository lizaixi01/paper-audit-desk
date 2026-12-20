import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s72

open scoped BigOperators

def symmetric {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j k, T i j k = T j i k) ∧ (∀ i j k, T i j k = T i k j)
def gram {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∃ r : ℕ, ∃ w : Fin r → ℝ, ∃ v : Fin r → Fin n → ℝ,
    (∀ i, 0 ≤ w i) ∧ ∀ i j k, T i j k = ∑ p, w p*v p i*v p j*v p k
def claim_1 : Prop :=
  ∀ (n : ℕ) (T : Fin n → Fin n → Fin n → ℝ), symmetric T → gram T

end Audit.A3816s72
