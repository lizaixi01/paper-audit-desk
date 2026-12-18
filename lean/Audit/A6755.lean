import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6755

/-- Strict square lower bound, printed version: for 0 <= a, b <= 1 with b != a,
the expression b^2/a + (1-b)^2/(1-a) is strictly larger than 1.
a is kept in (0,1) because the printed expression is undefined at a = 0 and a = 1. -/
def claim_9 : Prop :=
  ∀ a b : ℝ, 0 < a → a < 1 → 0 ≤ b → b ≤ 1 → b ≠ a →
    1 < b ^ 2 / a + (1 - b) ^ 2 / (1 - a)

/-- Partition counts, printed version: with I_m = [m/M, (m+1)/M) for m = 1, ..., M
and y_m the number of 1 <= n <= N with x n in I_m, the sum of the y_m is N.
The hypothesis on x n is the closed unit interval [0,1] used by the paper. -/
def claim_13 : Prop := by
  classical
  exact ∀ (x : ℕ → ℝ) (N M : ℕ), 0 < M →
    (∀ n ∈ Finset.Icc 1 N, x n ∈ Set.Icc (0 : ℝ) 1) →
    ∑ m ∈ Finset.Icc 1 M,
      ((Finset.filter
        (fun n => x n ∈ Set.Ico ((m : ℝ) / (M : ℝ)) (((m : ℝ) + 1) / (M : ℝ)))
        (Finset.Icc 1 N)).card : ℝ) = (N : ℝ)

theorem aux_identity (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    b ^ 2 / a + (1 - b) ^ 2 / (1 - a) = 1 + (b - a) ^ 2 / (a * (1 - a)) := by
  have h1 : a ≠ 0 := ne_of_gt ha
  have h2 : (1 - a) ≠ 0 := by linarith
  have h3 : a * (1 - a) ≠ 0 := mul_ne_zero h1 h2
  field_simp
  ring

theorem prove_claim_9 : claim_9 := by
  intro a b ha ha1 hb0 hb1 hb
  rw [aux_identity a b ha ha1]
  have hpos : 0 < (b - a) ^ 2 / (a * (1 - a)) := by
    apply div_pos
    · exact sq_pos_of_ne_zero (sub_ne_zero.mpr hb)
    · exact mul_pos ha (by linarith)
  linarith
theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have h1 := h (fun _ => 0) 1 1 (by norm_num) (by intro n hn; simp)
  simp at h1

end Audit.A6755
