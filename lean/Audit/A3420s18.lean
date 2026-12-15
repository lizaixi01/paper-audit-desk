import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s18

open MeasureTheory

noncomputable def s_47 (n : ℕ) : ℕ :=
  (Nat.factorial n) ^ 2 *
    ∑ k1 ∈ Finset.range (n + 1),
      ∑ k2 ∈ Finset.range (n + 1 - k1),
        ∑ k3 ∈ Finset.range (n + 1 - k1 - k2),
          ∑ k4 ∈ Finset.range (n + 1 - k1 - k2 - k3),
            (Nat.choose n k1 * Nat.choose (n - k1) k2 *
              Nat.choose (n - k1 - k2) k3 * Nat.choose (n - k1 - k2 - k3) k4) ^ 2

noncomputable def a_47 (n : ℕ) : ℕ :=
  Nat.choose (2 * n) n *
    ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j) ^ 2 * Nat.choose (2 * j) j * Nat.choose (2 * n - 2 * j) (n - j)

noncomputable def lgf_47 (z : ℝ) : ℝ :=
  (1 / Real.pi ^ 4) *
    ∫ k1 in (0 : ℝ)..Real.pi,
      ∫ k2 in (0 : ℝ)..Real.pi,
        ∫ k3 in (0 : ℝ)..Real.pi,
          ∫ k4 in (0 : ℝ)..Real.pi,
            1 / (1 - z * (Real.cos k1 * Real.cos k2 * Real.cos k3 * Real.cos k4 +
              Real.sin k1 * Real.sin k2 * Real.sin k3 * Real.sin k4))

def claim_1 : Prop :=
  ∀ n : ℕ, s_47 n = a_47 n ∧
  ∀ z : ℝ, |z| < 1 → HasSum (fun n : ℕ => (a_47 n : ℝ) * z ^ (2 * n)) (lgf_47 z)

end Audit.A3420s18
