import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s8

noncomputable def exponentialSum (P : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ P, (c p / (p : ℂ)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (p : ℂ))

noncomputable def exceptionalFrequencies (a : ℕ) (h b : ℤ) (eps : ℝ) (H : ℕ) (P : Finset ℕ) (c : ℕ → ℂ) : Set (ZMod H) :=
  { ξ | ∃ η : ZMod a, ‖exponentialSum P c (-(((b + h : ℤ) : ℝ) * (η.val : ℝ) / (a : ℝ) - (h : ℝ) * (ξ.val : ℝ) / (H : ℝ)))‖ ≥ eps ^ 2 / Real.log (H : ℝ) }

def claim_1 : Prop :=
  ∀ (a : ℕ) (ha : 0 < a) (h b : ℤ) (hh : h ≠ 0) (eps : ℝ) (heps : 0 < eps)
    (H : ℕ) (hH : 0 < H) (haH : a ∣ H)
    (g1 g2 : ℕ → ℂ)
    (hg1 : ∀ n, ‖g1 n‖ = 1)
    (hg2 : ∀ n, ‖g2 n‖ = 1)
    (hg1m : ∀ m n, 1 ≤ m → 1 ≤ n → g1 (m * n) = g1 m * g1 n)
    (hg2m : ∀ m n, 1 ≤ m → 1 ≤ n → g2 (m * n) = g2 m * g2 n)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ (eps ^ 2 / 2) * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ eps ^ 2 * (H : ℝ)),
    ∃ C : ℝ, 0 ≤ C ∧
      (exceptionalFrequencies a h b eps H P (fun p => star (g1 p) * star (g2 p))).ncard ≤ C

end Audit.A3478s8
