import Mathlib
import Audit.A2568

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8346

open Audit.A2568

open scoped ComplexOrder

noncomputable def lagC (d m k : ℕ) : ℝ :=
  (m.choose (d-k) : ℝ) * (-(m : ℝ))^k / k.factorial

noncomputable def lagVal (d m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d+1), lagC d m k * x^k

noncomputable def lagFirst (d m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range d, ((k:ℝ)+1) * lagC d m (k+1) * x^k

noncomputable def lagSecond (d m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range d, ((k:ℝ)+1) * lagC d m (k+1) * (k * x^(k-1))

lemma lagVal_cast (d m : ℕ) (x : ℝ) :
    (lagVal d m x : ℂ) = lag (d := d) m x := by
  unfold lagVal lag
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold lagC
  push_cast
  rw [mul_pow]
  ring

lemma lagVal_deriv (d m : ℕ) (x : ℝ) :
    HasDerivAt (lagVal d m) (lagFirst d m x) x := by
  have h := HasDerivAt.fun_sum (u := Finset.range (d+1))
    (A := fun k t => lagC d m k * t^k)
    (A' := fun k => lagC d m k * ((k:ℝ) * x^(k-1)))
    (fun k _ => ((hasDerivAt_id' x).fun_pow k).const_mul (lagC d m k) |>.congr_deriv (by ring))
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel] at h
  refine h.congr_deriv (Finset.sum_congr rfl fun k _ => ?_)
  ring

lemma lagFirst_deriv (d m : ℕ) (x : ℝ) :
    HasDerivAt (lagFirst d m) (lagSecond d m x) x := by
  refine HasDerivAt.fun_sum (u := Finset.range d)
    (A := fun k t => ((k:ℝ)+1) * lagC d m (k+1) * t^k) fun k _ => ?_
  refine (((hasDerivAt_id' x).fun_pow k).const_mul (((k:ℝ)+1) * lagC d m (k+1))).congr_deriv ?_
  ring

lemma lag_choose (m j : ℕ) :
    (m.choose (j+1) : ℝ) * (j+1) = (m.choose j : ℝ) * ((m:ℝ)-j) := by
  by_cases hj : j ≤ m
  · have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq m j)
    push_cast [Nat.cast_sub hj] at h
    exact h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j+1),
      Nat.choose_eq_zero_of_lt (by omega : m < j)]
    simp

lemma lag_coeff (d m k : ℕ) (hk : k < d) :
    ((k:ℝ)+1) * lagC d m (k+1) * ((m:ℝ)-d+k+1) =
      -(m:ℝ) * ((d:ℝ)-k) * lagC d m k := by
  have h := lag_choose m (d-(k+1))
  rw [show d-(k+1)+1 = d-k by omega] at h
  push_cast [Nat.cast_sub hk] at h
  unfold lagC
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hf : (0:ℝ) < k.factorial := by positivity
  field_simp
  linear_combination ((m:ℝ) * (-(m:ℝ))^k) * h

lemma lagODE (d m : ℕ) (x : ℝ) :
    x * lagSecond d m x + ((m:ℝ)-d+1-m*x) * lagFirst d m x +
      d*(m:ℝ) * lagVal d m x = 0 := by
  have hEuler : x * lagFirst d m x =
      ∑ k ∈ Finset.range (d+1), ((k:ℝ) * lagC d m k * x^k) := by
    unfold lagFirst
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    ring
  have h : x * lagSecond d m x + ((m:ℝ)-d+1) * lagFirst d m x +
      (d*(m:ℝ) * lagVal d m x - m*(x*lagFirst d m x)) = 0 := by
    rw [hEuler]
    unfold lagSecond lagFirst lagVal
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ, show d*(m:ℝ)*(lagC d m d * x^d) - m*(d * lagC d m d * x^d) = 0 by ring,
      add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hp : x * ((k:ℝ) * x^(k-1)) = k * x^k := by
      cases k with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one, pow_succ]; ring
    have hc := lag_coeff d m k (Finset.mem_range.mp hk)
    linear_combination x^k * hc + (((k:ℝ)+1) * lagC d m (k+1)) * hp
  linear_combination h

structure LagData (d m : ℕ) (r : ℝ) (a : Fin d → ℝ) : Prop where
  largest : maxroot (lag (d := d) m) r
  bound : ∀ i, a i ≤ r
  attains : ∃ i, a i = r
  prodEq : ∃ c : ℝ, ∀ x : ℝ, lagVal d m x = c * ∏ i, (x - a i)

lemma lagData_exists (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∃ r : ℝ, ∃ a : Fin d → ℝ, LagData d m r a := by
  obtain ⟨c,hc,hmix⟩ := prove_claim_34 d m hd hm
  have hp : ((1 / (m:ℂ)) • (1 : Mat d)).PosSemidef := by
    apply Matrix.PosSemidef.one.smul
    positivity
  obtain ⟨a,hmono,K,hK,hfact⟩ := prove_claim_18 d m
    (fun _ : Fin m => (1 / (m:ℂ)) • (1 : Mat d)) (fun _ => hp)
  let j : Fin d := ⟨d-1,by omega⟩
  have hmax (i : Fin d) : a i ≤ a j := hmono (show i.val ≤ d-1 by omega)
  have he (x : ℝ) : lag (d := d) m x = ((K:ℂ) / c) * ∏ i, ((x:ℂ) - (a i:ℂ)) := by
    apply mul_left_cancel₀ hc
    rw [← hmix, hfact]
    field_simp
  refine ⟨a j,a,⟨?_,?_⟩,hmax,⟨j,rfl⟩,((K:ℂ) / c).re,?_⟩
  · rw [he, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero]
  · intro s hs
    by_contra! h
    rw [he] at hs
    have nz : ((K:ℂ) / c) ≠ 0 := div_ne_zero (by exact_mod_cast hK.ne') hc
    refine (mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr ?_)) hs
    intro i _
    exact sub_ne_zero.mpr (by exact_mod_cast ((hmax i).trans_lt h).ne')
  · intro x
    have H := (lagVal_cast d m x).trans (he x)
    rw [show (∏ i, ((x:ℂ) - (a i:ℂ))) = ((∏ i, (x - a i) : ℝ) : ℂ) by push_cast; rfl] at H
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using congrArg Complex.re H

noncomputable def lagG {d : ℕ} (a : Fin d → ℝ) (x : ℝ) : ℝ := ∑ i, 1 / (x-a i)

noncomputable def lagH {d : ℕ} (a : Fin d → ℝ) (x : ℝ) : ℝ := ∑ i, (1 / (x-a i))^2

lemma lagG_deriv {d m : ℕ} {r x : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hx : r < x) :
    HasDerivAt (lagG a) (-lagH a x) x := by
  unfold lagH
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (A := fun i t => 1 / (t-a i)) fun i _ => ?_
  have hn : x - a i ≠ 0 := (sub_pos.mpr ((h.bound i).trans_lt hx)).ne'
  simpa only [one_div, inv_pow, neg_div] using
    (((hasDerivAt_id' x).sub_const (a i)).fun_inv hn)

lemma lagFirst_eq {d m : ℕ} {r x : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hx : r < x) :
    lagFirst d m x = lagVal d m x * lagG a x := by
  obtain ⟨c,hc⟩ := h.prodEq
  have hd := HasDerivAt.fun_finsetProd (x := x) (u := Finset.univ)
    (f := fun i t => t - a i) (f' := fun _ => 1)
    (fun i _ => (hasDerivAt_id' x).sub_const (a i))
  have hv := lagVal_deriv d m x
  rw [show lagVal d m = _ from funext hc] at hv
  rw [hv.unique (hd.const_mul c), hc, mul_assoc]
  unfold lagG
  rw [Finset.mul_sum (a := ∏ i, (x - a i))]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : x - a i ≠ 0 := (sub_pos.mpr ((h.bound i).trans_lt hx)).ne'
  rw [smul_eq_mul, mul_one, ← Finset.prod_erase_mul _ _ hi]
  field_simp

lemma lagPot_eq {d m : ℕ} {r x : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hx : r < x) :
    x * (lagG a x ^ 2 - lagH a x) + ((m:ℝ)-d+1-m*x) * lagG a x + d*(m:ℝ) = 0 := by
  have nz : lagVal d m x ≠ 0 := by
    intro hz
    apply hx.not_ge
    apply h.largest.2 x
    rw [← lagVal_cast, hz, Complex.ofReal_zero]
  have hd : HasDerivAt (lagFirst d m)
      (lagFirst d m x * lagG a x + lagVal d m x * -lagH a x) x := by
    refine ((lagVal_deriv d m x).fun_mul (lagG_deriv h hx)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y hy using lagFirst_eq h hy
  have he := lagODE d m x
  rw [(lagFirst_deriv d m x).unique hd, lagFirst_eq h hx] at he
  apply mul_left_cancel₀ nz
  linear_combination he

lemma lagG_lower {d m : ℕ} {r x : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hx : r < x) :
    1/(x-r) ≤ lagG a x := by
  obtain ⟨i,hi⟩ := h.attains
  unfold lagG
  have hn (j : Fin d) (_ : j ∈ Finset.univ) : (0:ℝ) ≤ 1/(x-a j) :=
    (one_div_pos.mpr (sub_pos.mpr ((h.bound j).trans_lt hx))).le
  simpa only [hi] using Finset.single_le_sum hn (Finset.mem_univ i)

lemma lagG_upper {d m : ℕ} {r x : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hx : r < x) :
    lagG a x ≤ d / (x-r) := by
  calc
    _ ≤ ∑ _ : Fin d, 1/(x-r) := Finset.sum_le_sum fun i _ =>
          one_div_le_one_div_of_le (sub_pos.mpr hx) (sub_le_sub_left (h.bound i) _)
    _ = _ := by simp [div_eq_mul_inv]

lemma lagH_upper {d m : ℕ} {r x : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hx : r < x) :
    lagH a x ≤ lagG a x / (x-r) := by
  unfold lagH lagG
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := one_div_le_one_div_of_le (sub_pos.mpr hx) (sub_le_sub_left (h.bound i) x)
  have hp := one_div_pos.mpr (sub_pos.mpr ((h.bound i).trans_lt hx))
  simpa only [pow_two, mul_one_div] using mul_le_mul_of_nonneg_left hi hp.le

lemma lagG_level {d m : ℕ} {r G : ℝ} {a : Fin d → ℝ} (h : LagData d m r a) (hG : 0 < G) :
    ∃ x : ℝ, r < x ∧ lagG a x = G := by
  obtain ⟨i,_⟩ := h.attains
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt))
  have ht : r + 1/G ≤ r + d/G := add_le_add_right (div_le_div_of_nonneg_right hd hG.le) _
  have hl : r < r + 1/G := lt_add_of_pos_right r (by positivity)
  have hu : r < r + d/G := hl.trans_le ht
  have h1 := lagG_lower h hl
  have h2 := lagG_upper h hu
  rw [add_sub_cancel_left, one_div_one_div] at h1
  have hd' : (d:ℝ) ≠ 0 := by linarith
  rw [add_sub_cancel_left, div_div_cancel₀ hd'] at h2
  have hc : ContinuousOn (lagG a) (Set.Icc (r + 1/G) (r + d/G)) :=
    fun _ hy => (lagG_deriv h (hl.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc' ht hc (show G ∈ _ from ⟨h2,h1⟩)
  exact ⟨x,hl.trans_le hx.1,hg⟩

lemma lag_upper_edge {d m : ℕ} {r s ε : ℝ} {a : Fin d → ℝ} (h : LagData d m r a)
    (hm : 0 < (m:ℝ)) (hs : 0 < s) (hd : (d:ℝ) = m*s^2) (he : 0 < ε)
    (hlarge : (1+s)/ε < m) : r < (1+s)^2 + ε := by
  obtain ⟨x,hx,hg⟩ := lagG_level h (show 0 < (m:ℝ)*s/(1+s) by positivity)
  apply hx.trans
  by_cases hxp : 0 < x
  · have hH : 0 ≤ lagH a x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have ho := lagPot_eq h hx
    rw [hg,hd] at ho
    have heq : (m:ℝ)*s*(m*((1+s)^2-x)+(1+s)) = x*lagH a x*(1+s)^2 := by
      have hp : 0 < 1+s := by positivity
      field_simp at ho
      linear_combination ho
    have hbound : 0 ≤ (m:ℝ)*((1+s)^2-x)+(1+s) := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos hm hs)
      rw [heq]
      positivity
    have hstrict := (div_lt_iff₀ he).mp hlarge
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hbound,hstrict]
  · exact lt_of_le_of_lt (le_of_not_gt hxp) (by positivity)

lemma lag_lower_edge {d m : ℕ} {r s ε X u : ℝ} {a : Fin d → ℝ} (h : LagData d m r a)
    (hd : (d:ℝ) = m*s^2) (he : 0 < ε) (hX : 0 < X) (hu : u^2 = X)
    (hnear : (1+s)^2 - ε/2 ≤ X) (hgap : 0 < 1-(u-s)^2)
    (hlarge : X / (ε/2) / (1-(u-s)^2) < m) : (1+s)^2 - ε < r := by
  by_contra! hsmall
  have hx : r < X := by linarith
  have hdist : ε/2 ≤ X-r := by linarith
  have hg : 0 < lagG a X :=
    (one_div_pos.mpr (sub_pos.mpr hx)).trans_le (lagG_lower h hx)
  have hbound := (lagH_upper h hx).trans
    (div_le_div_of_nonneg_left hg.le (by positivity) hdist)
  have ho := lagPot_eq h hx
  rw [hd] at ho
  have heq : X*lagH a X = (u*lagG a X - (m:ℝ)*s)^2 +
      ((m:ℝ)*(1-(u-s)^2)+1)*lagG a X := by
    linear_combination -ho + ((m:ℝ)*lagG a X - lagG a X ^ 2) * hu
  have h1 := mul_le_mul_of_nonneg_left hbound hX.le
  rw [heq] at h1
  have h2 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hgap).mp hlarge) hg
  rw [div_mul_eq_mul_div] at h2
  rw [← mul_div_assoc] at h1
  linarith only [h1,h2,hg,sq_nonneg (u*lagG a X - (m:ℝ)*s)]

theorem prove_claim_36 : Audit.A2568.claim_36 := by
  intro a b ha hb ε he
  let s := Real.sqrt ((a:ℝ)/b)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s^2 = (a:ℝ)/b := Real.sq_sqrt (by positivity)
  let X := (1+s)^2 - min (ε/2) s
  let u := Real.sqrt X
  have hnear : (1+s)^2 - ε/2 ≤ X := sub_le_sub_left (min_le_left _ _) _
  have hlt : X < (1+s)^2 := sub_lt_self _ (lt_min (by positivity) hs)
  have hgt : s^2 < X := by
    unfold X
    linarith [min_le_right (ε/2) s]
  have hX : 0 < X := (sq_nonneg _).trans_lt hgt
  have hu : u^2 = X := Real.sq_sqrt hX.le
  have hu0 : 0 < u := Real.sqrt_pos.mpr hX
  have hu1 : s < u := by nlinarith
  have hu2 : u < 1+s := by nlinarith
  have hgap : 0 < 1-(u-s)^2 := by nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max ((1+s)/ε) (X/(ε/2)/(1-(u-s)^2)))
  refine ⟨N,fun k hk hk' => ?_⟩
  have hm : 0 < (↑(k*b):ℝ) := by positivity
  have hd : (↑(k*a):ℝ) = ↑(k*b)*s^2 := by
    rw [hs2]
    push_cast
    field_simp
  have hbig : (N:ℝ) ≤ ↑(k*b) := by
    exact_mod_cast hk.trans (Nat.le_mul_of_pos_right k hb)
  obtain ⟨r,t,h⟩ := lagData_exists (k*a) (k*b) (by positivity) (by positivity)
  refine ⟨r,h.largest,abs_lt.mpr ?_⟩
  obtain ⟨hl,hr⟩ := max_lt_iff.mp (hN.trans_le hbig)
  change -ε < r-(1+s)^2 ∧ r-(1+s)^2 < ε
  constructor
  · linarith only [lag_lower_edge h hd he hX hu hnear hgap hr]
  · linarith only [lag_upper_edge h hm hs hd he hl]

end Sub.S8346
