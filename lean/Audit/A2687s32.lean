import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2687s32

def factorialSet (n : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 n).filter (fun j => n ≤ 2 * j)).image (fun j => Nat.factorial n / j)

def claim_1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ x ∈ factorialSet n, ∀ y ∈ factorialSet n,
    Nat.factorial (n - 2) ≤ Nat.gcd x y) ∧
  (∀ c : ℝ, 0 < c → ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ d : ℕ, C * (Nat.factorial (n - 2) : ℝ) ≤ (d : ℝ) →
      (((factorialSet n).filter (fun x => d ∣ x)).card : ℝ) < c * ((factorialSet n).card : ℝ))

end Audit.A2687s32
