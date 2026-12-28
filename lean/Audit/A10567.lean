import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10567

open Finset Filter
open scoped Topology

-- H j m sums the products of reciprocals over all decreasing chains of
-- length j in {1,...,m}. The first index is k+1 and the rest are at most k.
noncomputable def harm51 : ℕ → ℕ → ℝ
  | 0, _ => 1
  | j+1, m => ∑ k ∈ range m, harm51 j k / ((k : ℝ)+1)

noncomputable def a51 (n j : ℕ) : ℝ :=
  ((j+1).factorial : ℝ) * ((n-1).factorial : ℝ) * harm51 j (n-1)

noncomputable def term51 (n j : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^n / x^n / Real.log x ^ (j+2)

noncomputable def formula51 (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, a51 n j * term51 n j x
private theorem factorial51_pred (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  have h := Nat.factorial_succ (n - 1)
  rw [Nat.sub_add_cancel hn] at h
  rw [h, Nat.cast_mul]

theorem a51_base (n : ℕ) (hn : 0 < n) :
    a51 (n + 1) 0 = (n : ℝ) * a51 n 0 := by
  unfold a51
  rw [Nat.add_sub_cancel, factorial51_pred n hn]
  simp only [harm51]
  ring

theorem a51_step (n j : ℕ) (hn : 0 < n) :
    a51 (n + 1) (j + 1) = (n : ℝ) * a51 n (j + 1) + ((j : ℝ) + 2) * a51 n j := by
  have hs (m : ℕ) : harm51 (j + 1) (m + 1) =
      harm51 (j + 1) m + harm51 j m / ((m : ℝ) + 1) := by
    simp only [harm51, Finset.sum_range_succ]
  have hstep := hs (n - 1)
  rw [Nat.sub_add_cancel hn, ← Nat.cast_add_one, Nat.sub_add_cancel hn] at hstep
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold a51
  rw [Nat.add_sub_cancel, hstep, factorial51_pred n hn, Nat.factorial_succ (j + 1),
    Nat.cast_mul, Nat.cast_add_one (j + 1), Nat.cast_add_one j]
  field_simp
  ring

theorem a51_end (n : ℕ) (hn : 0 < n) : a51 n n = 0 := by
  have hz : ∀ j m : ℕ, m < j → harm51 j m = 0 := by
    intro j
    induction j with
    | zero =>
      intro m h
      exact (Nat.not_lt_zero m h).elim
    | succ j ih =>
      intro m h
      rw [harm51]
      apply Finset.sum_eq_zero
      intro k hk
      rw [ih k (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_lt_succ h)), zero_div]
  rw [a51, hz n (n - 1) (Nat.sub_lt hn Nat.one_pos), mul_zero]
theorem term51_deriv (n j : ℕ) (x : ℝ) (hx : 0 < x) (h1 : x ≠ 1) :
    HasDerivAt (term51 n j)
      ((n : ℝ) * term51 (n+1) j x + ((j : ℝ)+2) * term51 (n+1) (j+1) x) x := by
  have hx0 := hx.ne'
  have hl := Real.log_ne_zero_of_pos_of_ne_one hx h1
  -- This form of the power rule also works at n = 0.
  have hp : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ n / x) x := by
    refine (hasDerivAt_pow n x).congr_deriv ?_
    cases n with
    | zero => simp
    | succ k =>
      rw [show Nat.succ k - 1 = k by rfl, pow_succ x k]
      field_simp [hx0]
  have hn := (hasDerivAt_const x ((-1 : ℝ)^n)).fun_div hp (pow_ne_zero n hx0)
  have hd := (Real.hasDerivAt_log hx0).fun_pow (j+2)
  refine (hn.fun_div hd (pow_ne_zero (j+2) hl)).congr_deriv ?_
  simp only [term51, Nat.cast_add, Nat.cast_ofNat, show j + 2 - 1 = j + 1 by rfl,
    pow_succ (-1 : ℝ) n, pow_succ x n]
  field_simp [hx0, hl]
  ring
theorem formula51_deriv (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) (h1 : x ≠ 1) :
    HasDerivAt (formula51 n) (formula51 (n+1) x) x := by
  let F (j : ℕ) := a51 n j * ((n : ℝ) * term51 (n+1) j x)
  let G (j : ℕ) := a51 n j * (((j : ℝ)+2) * term51 (n+1) (j+1) x)
  -- Reindex the unshifted contributions using the vanishing top coefficient.
  have hzero : F n = 0 := by simp only [F, a51_end n hn, zero_mul]
  have hshift : (∑ j ∈ range n, F (j+1)) + F 0 = ∑ j ∈ range n, F j := by
    rw [← sum_range_succ' F n, sum_range_succ F n, hzero, add_zero]
  have hsum : formula51 (n+1) x = ∑ j ∈ range n, (F j + G j) := by
    calc
      formula51 (n+1) x = (∑ j ∈ range n, (F (j+1) + G j)) + F 0 := by
        rw [formula51, sum_range_succ']
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) ?_
        · intro j _
          rw [a51_step n j hn]
          dsimp only [F, G]
          ring
        · rw [a51_base n hn]
          dsimp only [F]
          ring
      _ = ∑ j ∈ range n, (F j + G j) := by
        rw [sum_add_distrib, sum_add_distrib, add_right_comm, hshift]
  rw [hsum]
  refine HasDerivAt.fun_sum (u := range n) (A := fun j y => a51 n j * term51 n j y)
    (A' := fun j => F j + G j) ?_
  intro j _
  dsimp only [F, G]
  rw [← mul_add]
  exact (term51_deriv n j x hx h1).const_mul (a51 n j)
-- Theorem 2.1. The index shift j = i-2 includes the first coefficient
-- (n-1)! via the empty chain. Positive orders are specified in the introduction.
-- [REPAIR] IMPLICIT_GUARD: in the real logarithm domain x > 0, exclude x = 1
-- because the reciprocal of log x is not defined there.
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 < x → x ≠ 1 →
    iteratedDeriv n (fun y : ℝ => 1 / Real.log y) x = formula51 n x

theorem prove_claim_1 : claim_1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro x hx h1
    have hlog := Real.log_ne_zero_of_pos_of_ne_one hx h1
    have hd := (hasDerivAt_const x (1 : ℝ)).fun_div (Real.hasDerivAt_log hx.ne') hlog
    rw [iteratedDeriv_one, hd.deriv]
    simp [formula51, a51, harm51, term51, Nat.factorial]
    <;> field_simp
    <;> ring
  | succ n hn ih =>
    intro x hx h1
    have he : iteratedDeriv n (fun y : ℝ => 1 / Real.log y) =ᶠ[𝓝 x] formula51 n := by
      filter_upwards [lt_mem_nhds hx, eventually_ne_nhds h1] with y hy hy'
      exact ih y hy hy'
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (formula51_deriv n hn x hx h1).deriv

end Audit.A10567
