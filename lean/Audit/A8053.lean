import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8053

def claim_1 : Prop :=
  ∀ (n : ℕ) (y : ℕ → ℝ), (∀ i < n, 0 ≤ y i) →
    (∑ i ∈ Finset.range n, y i / Real.sqrt (∑ j ∈ Finset.range (i + 1), y j)) ≤
      2 * Real.sqrt (∑ i ∈ Finset.range n, y i)

theorem sqrt_increment (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b / Real.sqrt (a + b) ≤ 2 * (Real.sqrt (a + b) - Real.sqrt a) := by
  by_cases hz : a + b = 0
  · have hza : a = 0 := by linarith
    have hzb : b = 0 := by linarith
    simp [hza, hzb]
  · have hp : 0 < Real.sqrt (a + b) := Real.sqrt_pos.2 (lt_of_le_of_ne (by linarith) (Ne.symm hz))
    apply (div_le_iff₀ hp).2
    have hs := Real.sq_sqrt ha
    have ht := Real.sq_sqrt (show 0 ≤ a + b by linarith)
    nlinarith [sq_nonneg (Real.sqrt (a + b) - Real.sqrt a)]

theorem prove_claim_1 : claim_1 := by
  intro n y hy
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ∀ i < n, 0 ≤ y i := fun i hi => hy i (Nat.lt_succ_of_lt hi)
    have hs : 0 ≤ ∑ i ∈ Finset.range n, y i :=
      Finset.sum_nonneg fun i hi => hn i (Finset.mem_range.mp hi)
    have hb := sqrt_increment (∑ i ∈ Finset.range n, y i) (y n) hs (hy n (Nat.lt_succ_self n))
    have h := ih hn
    rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    linarith

end Audit.A8053
