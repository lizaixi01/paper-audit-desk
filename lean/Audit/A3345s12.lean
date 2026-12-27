import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3345s12

def shiftedInt (n : ℕ) (i : Fin (2 * n + 1)) : ℤ :=
  ((i : ℕ) : ℤ) - (n : ℤ)

def fourSquareCount (n : ℕ) : ℕ :=
  (Finset.univ.filter
    (fun v : Fin 4 → Fin (2 * n + 1) =>
      (∑ i : Fin 4, (shiftedInt n (v i)) ^ 2) = (n : ℤ))).card

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    fourSquareCount n =
      8 * (∑ d ∈ (Nat.divisors n).filter (fun d => ¬ (4 ∣ d)), d)

end Audit.A3345s12
