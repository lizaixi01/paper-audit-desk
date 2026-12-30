import Audit.A11137
import Audit.A11137s1
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11142

open Audit.A11137s1

open Finset
noncomputable def u153 (i : ℕ) : ℝ := (catalan i : ℝ) * (3/16 : ℝ)^i

theorem u153_dom (n : ℕ) : u153 n ≤ (3/4:ℝ)^n := by
  have le : (catalan n : ℝ) ≤ 4^n := by
    exact_mod_cast calc
      catalan n ≤ (n+1) * catalan n := Nat.le_mul_of_pos_left _ (by omega)
      _ = n.centralBinom := succ_mul_catalan_eq_centralBinom n
      _ ≤ 4^n := Nat.centralBinom_le_four_pow n
  unfold u153
  refine (mul_le_mul_of_nonneg_right le (show (0:ℝ) ≤ (3/16:ℝ)^n by positivity)).trans ?_
  rw [← mul_pow]
  norm_num

theorem summable153 : Summable u153 :=
  Summable.of_nonneg_of_le (fun n => by unfold u153; positivity) u153_dom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem fac153 (n : ℕ) : ((2*n).factorial : ℝ) =
    (catalan n : ℝ) * n.factorial * (n+1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  rw [← h, Nat.factorial_succ]
  push_cast
  ring

theorem ser153 (m k : ℕ) (hm : 2 ≤ m) :
    seriesPart m k = (1 / (2 * (3/16:ℝ)^m)) * u153 (k+m) := by
  unfold seriesPart u153
  rw [show 2*k+2*m-1 = 2*(k+m)-1 by omega, pow_add]
  have hf := fac153 (k+m)
  have ee (n : ℕ) (hn : 1 ≤ n) : n.factorial = n * (n-1).factorial := by
    simpa [Nat.sub_add_cancel hn] using Nat.factorial_succ (n-1)
  rw [ee (2*(k+m)) (by omega), ee (k+m) (by omega)] at hf
  push_cast at hf
  have hkm : (0:ℝ) < k+m := by positivity
  have he : ((2*(k+m)-1).factorial : ℝ) =
      (catalan (k+m) : ℝ) * (k+m-1).factorial * (k+m+1).factorial / 2 := by
    apply mul_left_cancel₀ hkm.ne'
    linear_combination hf / 2
  rw [he]
  have a : ((k+m-1).factorial : ℝ) ≠ 0 := by positivity
  have b : ((k+m+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem solution : Audit.A11137.claim_1 ↔ Audit.A11137s1.claim_1 := by
  constructor
  · intro h m
    refine ⟨fun hm => ?_, h m⟩
    have e : seriesPart m = fun k => (1 / (2 * (3/16:ℝ)^m)) * u153 (k+m) :=
      funext fun k => ser153 m k hm
    rw [e]
    exact ((summable_nat_add_iff m).mpr summable153).mul_left _
  · intro h m
    exact (h m).2

end Sub.S11142
