import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2527s4

noncomputable def fallingFact : ℝ → ℕ → ℝ
  | _, 0 => 1
  | x, n + 1 => fallingFact x n * (x - (n : ℝ))

noncomputable def S1lam (lam : ℝ) (n k : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => (((1 + t) ^ lam - 1) / lam) ^ k / (Nat.factorial k : ℝ)) 0

noncomputable def Tlam (lam : ℝ) (n k : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => ((1 + lam * t) ^ ((1 : ℝ) / (2 * lam)) - (1 + lam * t) ^ (-(1 : ℝ) / (2 * lam))) ^ k / (Nat.factorial k : ℝ)) 0

noncomputable def blam (lam : ℝ) (n k : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ => if t = 0 then (1 : ℝ) else (t / (((1 + t) ^ lam - 1) / lam)) ^ k) 0

def claim_1 : Prop :=
  ∀ (lam : ℝ) (n k : ℕ), lam ≠ 0 →
    (∑ m ∈ Finset.Icc k n, ∑ l ∈ Finset.Icc k m,
      Tlam lam l k * S1lam lam m l * (Nat.choose n m : ℝ) * fallingFact ((k : ℝ) / 2) (n - m)) =
    (∑ m ∈ Finset.Icc k n,
      S1lam lam m k * blam lam (n - m) k * (Nat.choose n m : ℝ))

end Audit.A2527s4
