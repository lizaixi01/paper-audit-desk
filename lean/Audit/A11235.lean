import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11235

open Finset
open scoped Classical

noncomputable def euDet (z u v : ℂ) : ℝ := z.im * (u.re * v.im - u.im * v.re)
def EuCone {n : ℕ} (z : ℂ) (f : Fin n → ℂ) : Prop :=
  (∑ i, f i) ≠ 0 ∧ ∀ i j, i ≤ j →
    0 ≤ euDet z (f i) (f j) ∧ 0 ≤ euDet z (f j) (z * f i)
noncomputable def euNext {n : ℕ} (z : ℂ) (f : Fin n → ℂ) (m : ℕ) (i : Fin m) :=
  ∑ h : Fin n, if h.val * m < i.val * n then z * f h else f h


theorem euc_self (z u : ℂ) :
    euDet z u (z * u) = z.im ^ 2 * Complex.normSq u := by
  simp only [euDet, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

theorem euc_left {n : ℕ} (z : ℂ) (s : Finset (Fin n)) (f : Fin n → ℂ) (v : ℂ) :
    euDet z (∑ i ∈ s, f i) v = ∑ i ∈ s, euDet z (f i) v := by
  simp only [euDet, Complex.re_sum, Complex.im_sum, sum_mul, ← sum_sub_distrib, mul_sum]

theorem euc_right {n : ℕ} (z u : ℂ) (s : Finset (Fin n)) (f : Fin n → ℂ) :
    euDet z u (∑ i ∈ s, f i) = ∑ i ∈ s, euDet z u (f i) := by
  simp only [euDet, Complex.re_sum, Complex.im_sum, mul_sum, ← sum_sub_distrib]

theorem euc_blocks {n : ℕ} {z : ℂ} {f : Fin n → ℂ} (hf : EuCone z f)
    (s t : Finset (Fin n)) (hst : ∀ a ∈ s, ∀ b ∈ t, a ≤ b) :
    0 ≤ euDet z (∑ a ∈ s, f a) (∑ b ∈ t, f b) ∧
    0 ≤ euDet z (∑ b ∈ t, f b) (z * ∑ a ∈ s, f a) := by
  constructor
  · rw [euc_left]
    refine sum_nonneg fun a ha => ?_
    rw [euc_right]
    exact sum_nonneg fun b hb => (hf.2 a b (hst a ha b hb)).1
  · rw [mul_sum, euc_left]
    refine sum_nonneg fun b hb => ?_
    rw [euc_right]
    exact sum_nonneg fun a ha => (hf.2 a b (hst a ha b hb)).2

-- Only the middle block B changes when the ascent threshold increases.
theorem euc_middle (z T B : ℂ) (p : 0 ≤ euDet z B T) (q : 0 ≤ euDet z T (z * B)) :
    0 ≤ euDet z (T + B) (T + z * B) ∧
    0 ≤ euDet z (T + z * B) (z * (T + B)) := by
  constructor
  · have h : euDet z (T + B) (T + z * B) =
        euDet z B T + euDet z T (z * B) + euDet z B (z * B) := by
      simp only [euDet, Complex.add_re, Complex.add_im]
      ring
    rw [h, euc_self]
    exact add_nonneg (add_nonneg p q) (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  · have h : euDet z (T + z * B) (z * (T + B)) =
        euDet z T (z * T) + euDet z T (z * B) + Complex.normSq z * euDet z B T := by
      simp only [euDet, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply]
      ring
    rw [h, euc_self]
    exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) q)
      (mul_nonneg (Complex.normSq_nonneg _) p)

theorem euc_three (z A B C : ℂ)
    (ab : 0 ≤ euDet z A B ∧ 0 ≤ euDet z B (z * A))
    (bc : 0 ≤ euDet z B C ∧ 0 ≤ euDet z C (z * B)) :
    0 ≤ euDet z (z * A + C + B) (z * A + C + z * B) ∧
    0 ≤ euDet z (z * A + C + z * B) (z * (z * A + C + B)) := by
  apply euc_middle
  · have h : euDet z B (z * A + C) = euDet z B (z * A) + euDet z B C := by
      simp only [euDet, Complex.add_re, Complex.add_im]
      ring
    rw [h]
    exact add_nonneg ab.2 bc.1
  · have h : euDet z (z * A + C) (z * B) =
        Complex.normSq z * euDet z A B + euDet z C (z * B) := by
      simp only [euDet, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.normSq_apply]
      ring
    rw [h]
    exact add_nonneg (mul_nonneg (Complex.normSq_nonneg _) ab.1) bc.2

theorem euc_order {n m : ℕ} {z : ℂ} {f : Fin n → ℂ} (hf : EuCone z f)
    (i j : Fin m) (hij : i ≤ j) :
    0 ≤ euDet z (euNext z f m i) (euNext z f m j) ∧
    0 ≤ euDet z (euNext z f m j) (z * euNext z f m i) := by
  let a := univ.filter (fun h : Fin n => h.val * m < i.val * n)
  let b := univ.filter (fun h : Fin n => ¬ h.val * m < i.val * n ∧ h.val * m < j.val * n)
  let c := univ.filter (fun h : Fin n => ¬ h.val * m < j.val * n)
  have sep (x y : Fin n) (t : ℕ) (hx : x.val * m < t) (hy : ¬ y.val * m < t) : x ≤ y := by
    apply le_of_not_gt
    intro h
    exact hy (lt_of_le_of_lt (Nat.mul_le_mul_right m (show y.val ≤ x.val from le_of_lt h)) hx)
  have ab := euc_blocks hf a b fun x hx y hy =>
    sep x y _ (mem_filter.mp hx).2 (mem_filter.mp hy).2.1
  have bc := euc_blocks hf b c fun x hx y hy =>
    sep x y _ (mem_filter.mp hx).2.2 (mem_filter.mp hy).2
  have splitRow :
      euNext z f m i = z * (∑ x ∈ a, f x) + (∑ x ∈ c, f x) + (∑ x ∈ b, f x) ∧
      euNext z f m j = z * (∑ x ∈ a, f x) + (∑ x ∈ c, f x) + z * (∑ x ∈ b, f x) := by
    constructor <;>
      simp only [euNext, a, b, c, sum_filter, mul_sum, ← sum_add_distrib] <;>
      apply sum_congr rfl <;> intro x _
    all_goals
      by_cases hi : x.val * m < i.val * n
      · have hj := lt_of_lt_of_le hi (Nat.mul_le_mul_right n (show i.val ≤ j.val from hij))
        simp [hi, hj]
      · by_cases hj : x.val * m < j.val * n <;> simp [hi, hj]
  rw [splitRow.1, splitRow.2]
  exact euc_three z _ _ _ ab bc

theorem eu_cone {n : ℕ} {z : ℂ} (hz : z.im ≠ 0) {f : Fin n → ℂ} (hf : EuCone z f)
    {m : ℕ} (hm : 0 < m) : EuCone z (euNext z f m) := by
  refine ⟨?_, euc_order hf⟩
  let o : Fin m := ⟨0, hm⟩
  have ho : euNext z f m o ≠ 0 := by
    simpa [euNext, o] using hf.1
  have hpos : 0 < euDet z (∑ j, euNext z f m j) (z * euNext z f m o) := by
    rw [euc_left]
    refine sum_pos' (fun j _ => (euc_order hf o j (Nat.zero_le _)).2)
      ⟨o, mem_univ _, ?_⟩
    rw [euc_self]
    exact mul_pos (sq_pos_of_ne_zero hz) (Complex.normSq_pos.mpr ho)
  intro h
  rw [h] at hpos
  simp [euDet] at hpos


-- The input s is indexed from zero, so s k is the paper's s_{k+1}.
-- eufSize inserts the initial denominator s_0 = 1.
def eufSize (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => s k

-- The segment before e_n consists of e_0, ..., e_{n-1}, nested to the left.
-- Unit records the empty segment. Fin 1 forces the sentinel e_0 to equal zero.
def EufPrefix (s : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => EufPrefix s n × Fin (eufSize s n)

abbrev eufFintype (s : ℕ → ℕ) : (n : ℕ) → Fintype (EufPrefix s n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := eufFintype s n
    inferInstanceAs (Fintype (EufPrefix s n × Fin (eufSize s n)))

-- With e_n supplied separately, count each strict rise once, including at 0.
-- Cross multiplication preserves the comparison since all sizes are positive.
def eufAsc (s : ℕ → ℕ) : (n : ℕ) → EufPrefix s n → Fin (eufSize s n) → ℕ
  | 0, _, _ => 0
  | n + 1, e, i =>
    eufAsc s n e.1 e.2 + if e.2.val * s n < i.val * eufSize s n then 1 else 0

-- Evaluation of the generating polynomial. Each allowed tuple contributes
-- exactly one monomial, with exponent the ascent number of that tuple.
noncomputable def eufEulerian (s : ℕ → ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  letI := eufFintype s n
  ∑ e : EufPrefix s n × Fin (eufSize s n), z ^ eufAsc s n e.1 e.2

-- Theorem 1.1. Every complex zero has imaginary part zero.
def claim_1 : Prop :=
  ∀ s : ℕ → ℕ, (∀ k, 0 < s k) → ∀ n : ℕ, 0 < n →
    ∀ z : ℂ, eufEulerian s n z = 0 → z.im = 0

noncomputable def eufRow (s : ℕ → ℕ) (n : ℕ) (z : ℂ) (i : Fin (eufSize s n)) : ℂ :=
  letI := eufFintype s n
  ∑ e : EufPrefix s n, z ^ eufAsc s n e i

theorem eufSum (s : ℕ → ℕ) (n : ℕ) (z : ℂ) :
    eufEulerian s n z = ∑ i, eufRow s n z i := by
  let inst := eufFintype s n
  exact Fintype.sum_prod_type_right
    (fun e : EufPrefix s n × Fin (eufSize s n) => z ^ eufAsc s n e.1 e.2)

-- Group all prefixes by the previous last digit h, then append i.
theorem eufStep (s : ℕ → ℕ) (n : ℕ) (z : ℂ) :
    eufRow s (n + 1) z = euNext z (eufRow s n z) (s n) := by
  let inst := eufFintype s n
  funext i
  change (∑ e : EufPrefix s n × Fin (eufSize s n),
      z ^ (eufAsc s n e.1 e.2 + if e.2.val * s n < i.val * eufSize s n then 1 else 0)) =
    ∑ h : Fin (eufSize s n),
      if h.val * s n < i.val * eufSize s n then z * eufRow s n z h else eufRow s n z h
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hlt : h.val * s n < i.val * eufSize s n
  · simp only [hlt, ite_true, pow_succ, eufRow, ← Finset.sum_mul]
    exact mul_comm _ _
  · simp only [hlt, ite_false, Nat.add_zero, eufRow]

theorem eufZero (s : ℕ → ℕ) (z : ℂ) : EuCone z (eufRow s 0 z) := by
  have h0 : eufRow s 0 z = fun _ => 1 := by
    funext i
    change (∑ _ : Unit, z ^ (0 : ℕ)) = 1
    simp
  rw [h0]
  change EuCone z (fun _ : Fin 1 => (1 : ℂ))
  constructor
  · rw [Fintype.sum_unique]
    exact one_ne_zero
  · intro i j _
    simp [euDet, mul_self_nonneg]

theorem prove_claim_1 : claim_1 := by
  intro s hs n _ z hroot
  by_contra hz
  have hrow : ∀ k, EuCone z (eufRow s k z) := by
    intro k
    induction k with
    | zero => exact eufZero s z
    | succ k ih =>
      rw [eufStep]
      exact eu_cone hz ih (hs k)
  exact (hrow n).1 ((eufSum s n z).symm.trans hroot)

end Audit.A11235
