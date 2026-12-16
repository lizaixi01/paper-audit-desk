import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Audit.A4301

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4697

open Audit.A4301

lemma mPolyDx_weighted_monomial (c : ℝ) (i j r : ℕ) :
    mPolyDx^[r] (fun x y => c * x ^ i * y ^ j) =
      fun x y => c * (i : ℝ) ^ r * x ^ i * y ^ j := by
  induction r with
  | zero => funext x y; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    simp only [mPolyDx]
    have hd : HasDerivAt (fun x : ℝ => c * (i : ℝ) ^ r * x ^ i * y ^ j)
        (c * (i : ℝ) ^ r * ((i : ℝ) * x ^ (i - 1)) * y ^ j) x := by
      convert ((hasDerivAt_pow i x).const_mul (c * (i : ℝ) ^ r)).mul_const (y ^ j) using 1
    rw [hd.deriv]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring

lemma mPolyDy_weighted_monomial (c : ℝ) (i j r : ℕ) :
    mPolyDy^[r] (fun x y => c * x ^ i * y ^ j) =
      fun x y => c * (j : ℝ) ^ r * x ^ i * y ^ j := by
  induction r with
  | zero => funext x y; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    simp only [mPolyDy]
    have hd : HasDerivAt (fun y : ℝ => c * (j : ℝ) ^ r * x ^ i * y ^ j)
        (c * (j : ℝ) ^ r * x ^ i * ((j : ℝ) * y ^ (j - 1))) y := by
      convert ((hasDerivAt_pow j y).const_mul (c * (j : ℝ) ^ r * x ^ i)) using 1
    rw [hd.deriv]
    cases j with
    | zero => simp
    | succ j =>
      have hpow : y * y ^ (j + 1 - 1) = y ^ (j + 1) := by
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      calc
        y * (c * ((j + 1 : ℕ) : ℝ) ^ r * x ^ i *
            (((j + 1 : ℕ) : ℝ) * y ^ (j + 1 - 1))) =
            c * ((j + 1 : ℕ) : ℝ) ^ r * x ^ i *
              (((j + 1 : ℕ) : ℝ) * (y * y ^ (j + 1 - 1))) := by ring
        _ = c * ((j + 1 : ℕ) : ℝ) ^ r * x ^ i *
              (((j + 1 : ℕ) : ℝ) * y ^ (j + 1)) := by rw [hpow]
        _ = c * ((j + 1 : ℕ) : ℝ) ^ (r + 1) * x ^ i * y ^ (j + 1) := by
          rw [pow_succ]
          ring

lemma mPolyDx_monomial (c : ℝ) (i j : ℕ) (x y : ℝ) :
    mPolyDx (fun x y => c * x ^ i * y ^ j) x y =
      c * (i : ℝ) * x ^ i * y ^ j := by
  have h := congrFun (congrFun (mPolyDx_weighted_monomial c i j 1) x) y
  simpa only [Function.iterate_one, pow_one] using h

lemma mPolyDy_monomial (c : ℝ) (i j : ℕ) (x y : ℝ) :
    mPolyDy (fun x y => c * x ^ i * y ^ j) x y =
      c * (j : ℝ) * x ^ i * y ^ j := by
  have h := congrFun (congrFun (mPolyDy_weighted_monomial c i j 1) x) y
  simpa only [Function.iterate_one, pow_one] using h

lemma mPolyDx_iter_weighted_sum {α : Type} (s : Finset α) (c : α → ℝ)
    (i j : α → ℕ) (r : ℕ) :
    mPolyDx^[r] (fun x y => ∑ e ∈ s, c e * x ^ i e * y ^ j e) =
      fun x y => ∑ e ∈ s, c e * (i e : ℝ) ^ r * x ^ i e * y ^ j e := by
  induction r with
  | zero => funext x y; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    simp only [mPolyDx]
    rw [deriv_fun_sum]
    · rw [Finset.mul_sum]
      change (∑ e ∈ s, mPolyDx
        (fun x y => c e * (i e : ℝ) ^ r * x ^ i e * y ^ j e) x y) = _
      simp_rw [mPolyDx_monomial]
      apply Finset.sum_congr rfl
      intro e he
      rw [pow_succ]
      ring
    · intro e he
      exact ((differentiableAt_pow (i e)).const_mul (c e * (i e : ℝ) ^ r)).mul_const (y ^ j e)

lemma mPolyDy_iter_weighted_sum {α : Type} (s : Finset α) (c : α → ℝ)
    (i j : α → ℕ) (r : ℕ) :
    mPolyDy^[r] (fun x y => ∑ e ∈ s, c e * x ^ i e * y ^ j e) =
      fun x y => ∑ e ∈ s, c e * (j e : ℝ) ^ r * x ^ i e * y ^ j e := by
  induction r with
  | zero => funext x y; simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    simp only [mPolyDy]
    rw [deriv_fun_sum]
    · rw [Finset.mul_sum]
      change (∑ e ∈ s, mPolyDy
        (fun x y => c e * (j e : ℝ) ^ r * x ^ i e * y ^ j e) x y) = _
      simp_rw [mPolyDy_monomial]
      apply Finset.sum_congr rfl
      intro e he
      rw [pow_succ]
      ring
    · intro e he
      exact ((differentiableAt_pow (j e)).const_mul (c e * (j e : ℝ) ^ r * x ^ i e))

lemma mPoly_ops_formula {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r s : ℕ) (x y : ℝ) :
    (letI : DecidableRel G.Adj := Classical.decRel _
     (mPolyDx^[r] (mPolyDy^[s] (mPolyFun G))) x y =
      ∑ e ∈ G.edgeFinset,
        ((mPolyEdgeDegrees G e).1 : ℝ) ^ r *
          ((mPolyEdgeDegrees G e).2 : ℝ) ^ s *
          x ^ (mPolyEdgeDegrees G e).1 * y ^ (mPolyEdgeDegrees G e).2) := by
  classical
  unfold mPolyFun
  have hdy := mPolyDy_iter_weighted_sum G.edgeFinset (fun _ => 1)
    (fun e => (mPolyEdgeDegrees G e).1) (fun e => (mPolyEdgeDegrees G e).2) s
  simp only [one_mul] at hdy
  rw [hdy]
  have hdx := mPolyDx_iter_weighted_sum G.edgeFinset
    (fun e => ((mPolyEdgeDegrees G e).2 : ℝ) ^ s)
    (fun e => (mPolyEdgeDegrees G e).1) (fun e => (mPolyEdgeDegrees G e).2) r
  rw [hdx]
  apply Finset.sum_congr rfl
  intro e he
  ring

theorem prove_claim_1 : Audit.A4301.claim_1 := by
  intro V _ _ G a
  classical
  unfold degreeIndexFun evalNatFinsupp applyNatOps
  simp_rw [mPoly_ops_formula]
  simp only [one_pow, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro e he
  ring

end Sub.S4697
