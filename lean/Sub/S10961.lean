import Mathlib
import Audit.A7442

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10961

open Audit.A7442 Finset

theorem sumP (x : ℝ) : HasSum (poissonPMF x) 1 := by
  have h : HasSum (fun j : ℕ => x^j / (Nat.factorial j : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).hasSum
  unfold poissonPMF
  simpa [ ← mul_div_assoc, ← Real.exp_add] using h.mul_left (Real.exp (-x))

theorem nonnegP {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ poissonPMF x k := by
  unfold poissonPMF
  positivity

theorem nextP (x : ℝ) (j : ℕ) :
    poissonPMF x (j+1) * ((j:ℝ)+1) = x * poissonPMF x j := by
  unfold poissonPMF
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem meanP {x : ℝ} (hx : 0 ≤ x) (b : ℕ) :
    HasSum (fun j => poissonPMF x j * ((min j b : ℕ):ℝ)) (poissonTruncMean x b) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (nonnegP hx _) (by positivity)) ?_
    ((sumP x).mul_right (b:ℝ)).summable
  exact fun j => mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right j b) (nonnegP hx j)

theorem shortP {x : ℝ} (hx : 0 ≤ x) (b : ℕ) :
    (b:ℝ) - poissonTruncMean x b = ∑ j ∈ range b, poissonPMF x j * ((b:ℝ) - j) := by
  have full := ((sumP x).mul_right (b:ℝ)).sub (meanP hx b)
  simp only [one_mul, ← mul_sub] at full
  have zero : ∀ j ∉ range b, poissonPMF x j * ((b:ℝ) - (min j b:ℕ)) = 0 := by
    intro j hj
    rw [min_eq_right (le_of_not_gt (fun h => hj (mem_range.mpr h))),sub_self,mul_zero]
  rw [full.unique (hasSum_sum_of_ne_finset_zero zero)]
  exact sum_congr rfl fun j hj => by rw [min_eq_left (mem_range.mp hj).le]

theorem excessP {x : ℝ} (hx : 0 ≤ x) (b : ℕ) :
    HasSum (fun j : ℕ => poissonPMF x j * ((j:ℝ) - (min j b:ℕ))) (x - poissonTruncMean x b) := by
  have full : HasSum (fun j : ℕ => poissonPMF x j * (j:ℝ)) x := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [nextP] using (sumP x).mul_left x
  simpa only [← mul_sub] using full.sub (meanP hx b)

theorem convolveP (x y : ℝ) (l : ℕ) :
    (∑ j ∈ range (l+1), poissonPMF x j * poissonPMF y (l-j)) = poissonPMF (x+y) l := by
  unfold poissonPMF
  rw [add_pow, neg_add, Real.exp_add, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  have fac : (l.choose j:ℝ) * j.factorial * (l-j).factorial = l.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  field_simp
  rw [← fac]
  ring

theorem moveP (x : ℝ) (j : ℕ) :
    poissonPMF x (j+1) * ((j+1:ℕ):ℝ) = x * poissonPMF x j := by
  unfold poissonPMF
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

theorem momentP (b y : ℝ) (l : ℕ) :
    (b+1) * (∑ j ∈ range (l+1),
      poissonPMF (b*y) j * (j:ℝ) * poissonPMF y (l-j)) =
        b * (poissonPMF (b*y+y) l * (l:ℝ)) := by
  cases l with
  | zero => simp
  | succ l =>
    rw [Finset.sum_range_succ', moveP (b*y+y) l]
    simp only [moveP, Nat.add_sub_add_right, Nat.cast_zero, mul_zero,
      zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, convolveP]
    ring

theorem truncMomentP (b y : ℝ) (l : ℕ) :
    (b+1) * (∑ j ∈ range (l+1),
      poissonPMF (b*y) j * (b - j) * poissonPMF y (l-j)) =
        b * (poissonPMF (b*y+y) l * (b+1-l)) := by
  have eq (j : ℕ) : poissonPMF (b*y) j * (b-j) * poissonPMF y (l-j) =
      b * (poissonPMF (b*y) j * poissonPMF y (l-j)) -
        poissonPMF (b*y) j * j * poissonPMF y (l-j) := by ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, convolveP, mul_sub, momentP]
  ring

theorem triangleP (f g : ℕ → ℝ) (n : ℕ) :
    (∑ l ∈ range n, ∑ j ∈ range (l+1), f j * g (l-j)) =
      ∑ j ∈ range n, f j * ∑ k ∈ range (n-j), g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    have eq (j : ℕ) (hj : j ∈ range n) :
        f j * (∑ k ∈ range (n+1-j), g k) =
          f j * (∑ k ∈ range (n-j), g k) + f j * g (n-j) := by
      rw [show n+1-j = n-j+1 by rw [mem_range] at hj; omega, sum_range_succ, mul_add]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    · exact (sum_congr rfl eq).symm
    · simp

theorem compareP (y : ℝ) (hy : 0 ≤ y) (b : ℕ) :
    (b:ℝ) * (((b+1:ℕ):ℝ) - poissonTruncMean (((b+1:ℕ):ℝ)*y) (b+1)) ≤
      ((b:ℝ)+1) * ((b:ℝ) - poissonTruncMean ((b:ℝ)*y) b) := by
  rw [shortP (by positivity), shortP (by positivity)]
  let f (j : ℕ) := poissonPMF ((b:ℝ)*y) j * ((b:ℝ) - j)
  have sm : (∑ j ∈ range (b+1), f j) = ∑ j ∈ range b, f j := by
    rw [sum_range_succ]
    simp [f]
  have hsum :
      (∑ j ∈ range (b+1), f j * ∑ k ∈ range (b+1-j), poissonPMF y k) ≤
      ∑ j ∈ range b, f j := by
    rw [← sm]
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
    have hf : 0 ≤ f j := mul_nonneg (nonnegP (by positivity) _)
      (sub_nonneg.mpr (by exact_mod_cast hj'))
    exact mul_le_of_le_one_right hf
      (sum_le_hasSum _ (fun k _ => nonnegP hy k) (sumP y))
  push_cast
  rw [add_mul, one_mul, Finset.mul_sum]
  simp_rw [← truncMomentP]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left ((triangleP f (poissonPMF y) (b+1)).le.trans hsum)
    (show 0 ≤ (b:ℝ)+1 by positivity))

theorem monoStepP (s : ℝ) (hs : 0 < s) (b : ℕ) (hb : 1 ≤ b) :
    gFn b s ≤ gFn (b+1) s := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have cmp := compareP (s⁻¹) (by positivity) b
  simp only [← div_eq_mul_inv] at cmp
  unfold gFn
  rw [mul_div_assoc, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (le_trans hs.le (le_max_left _ _))
  rw [div_le_div_iff₀ bp (by positivity)]
  push_cast at cmp ⊢
  linarith

theorem monoP (s : ℝ) (hs : 0 < s) (b₁ b₂ : ℕ) (hb : 1 ≤ b₁) (le : b₁ ≤ b₂) :
    gFn b₁ s ≤ gFn b₂ s := by
  induction b₂, le using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact ih.trans (monoStepP s hs b (hb.trans h))

theorem centerIdxP (b : ℕ) (hb : 1 ≤ b) : 1 - gFn b 1 = poissonPMF b b := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b from hb)
  let f (j : ℕ) := poissonPMF b j * j
  have diff (j : ℕ) : poissonPMF b j * ((b:ℝ) - j) = f (j+1) - f j := by
    unfold f
    rw [Nat.cast_add, Nat.cast_one, nextP]
    ring
  have h := shortP hp.le b
  simp_rw [diff] at h
  rw [sum_range_sub, show f 0 = 0 by simp [f], sub_zero] at h
  unfold gFn
  rw [max_self, div_one, one_mul]
  unfold f at h
  field_simp
  linarith only [h]

theorem centerP (b : ℕ) (hb : 1 ≤ b) : 1 - gFn b 1 = poissonPMF b (b-1) := by
  rw [centerIdxP b hb]
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b from hb)
  have he := nextP (b:ℝ) (b-1)
  rw [Nat.sub_add_cancel hb, Nat.cast_sub hb, Nat.cast_one, sub_add_cancel, mul_comm] at he
  exact mul_left_cancel₀ hp.ne' he

theorem stirP (b : ℕ) (hb : 1 < b) :
    1 - 1 / Real.sqrt (2 * Real.pi * ((b : ℝ) - 1)) ≤ gFn b 1 := by
  have bp : (1 : ℝ) < b := by exact_mod_cast hb
  have hsub : 0 < (b:ℝ) - 1 := by linarith
  have hr : 0 < Real.sqrt (2 * Real.pi * ((b:ℝ) - 1)) := by positivity
  have hf : 0 < (b.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos b
  have he : Real.exp (-(b:ℝ)) * (b:ℝ)^b = ((b:ℝ) / Real.exp 1)^b := by
    rw [Real.exp_neg, div_pow, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, mul_comm]
  have hpm : poissonPMF b b ≤ 1 / Real.sqrt (2 * Real.pi * ((b:ℝ) - 1)) := by
    unfold poissonPMF
    rw [he, div_le_div_iff₀ hf hr, one_mul, mul_comm]
    apply le_trans _ (Stirling.le_factorial_stirling b)
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith only [hpm, centerIdxP b hb.le]

theorem scaleRatioP (b j : ℕ) (s : ℝ) (hs : 0 < s) :
    (Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) * poissonPMF b j) * s^b =
      poissonPMF ((b:ℝ)/s) j * s^j := by
  have ex : Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) * Real.exp (-(b:ℝ)) * s^b =
      Real.exp (-((b:ℝ)/s)) := by
    rw [show s^b = Real.exp ((b:ℝ) * Real.log s) by rw [Real.exp_nat_mul, Real.exp_log hs],
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold poissonPMF
  rw [← ex, div_pow]
  field_simp

theorem upperRatioP (b j : ℕ) (s : ℝ) (hs : 1 ≤ s) (hj : b < j) :
    s * poissonPMF ((b:ℝ)/s) j ≤ Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) * poissonPMF b j := by
  have pos : 0 < s := zero_lt_one.trans_le hs
  apply (mul_le_mul_iff_left₀ (pow_pos pos b)).mp
  rw [scaleRatioP b j s pos, mul_comm s, mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hj) (by unfold poissonPMF; positivity)

theorem lowerRatioP (b j : ℕ) (s : ℝ) (hs : 0 < s) (h : s ≤ 1) (hj : j < b) :
    poissonPMF ((b:ℝ)/s) j ≤ Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) * poissonPMF b j := by
  apply (mul_le_mul_iff_left₀ (pow_pos hs b)).mp
  rw [scaleRatioP b j s hs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h hj.le)
    (by unfold poissonPMF; positivity)

theorem smallLogP (s : ℝ) (hs : 0 < s) (h : s ≤ 1) :
    1 - 1/s - Real.log s ≤ -(1/(2*s))*(1-s)^2 := by
  have hyp := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr (Real.log_nonpos hs.le h))
  rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hs] at hyp
  calc
    _ ≤ 1 - 1/s + (s⁻¹ - s)/2 := by linarith only [hyp]
    _ = _ := by field_simp; ring

theorem relativeLossP (b : ℕ) (hb : 1 ≤ b) (s : ℝ) (hs : 0 < s) :
    1 - gFn b s ≤ Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) * (1 - gFn b 1) := by
  let R := Real.exp ((b:ℝ)*(1 - 1/s - Real.log s))
  have pos : 0 < (b:ℝ) := by positivity
  have la : (0:ℝ) ≤ b/s := by positivity
  have eq : (b:ℝ) * (1 - gFn b 1) = (b:ℝ) - poissonTruncMean b b := by
    simp only [gFn, max_self, one_mul, div_one]
    field_simp
  change 1 - gFn b s ≤ R * _
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm (b:ℝ) R,eq]
  rcases le_total s 1 with h|h
  · have e : (b:ℝ) * (1 - gFn b s) = (b:ℝ) - poissonTruncMean (b/s) b := by
      simp only [gFn, max_eq_right h, one_mul]; field_simp
    rw [e,shortP la,shortP pos.le,mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lowerRatioP b j s hs h (mem_range.mp hj))
      (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le))
  · have e : (b:ℝ) * (1 - gFn b s) = s * ((b:ℝ)/s - poissonTruncMean (b/s) b) := by
      simp only [gFn, max_eq_left h]; field_simp
    rw [e]
    refine hasSum_le ?_ ((excessP la b).mul_left s) ((excessP pos.le b).mul_left R)
    intro j
    rcases le_or_gt j b with hj|hj
    · simp [min_eq_left hj]
    · rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (upperRatioP b j s h hj)
        (sub_nonneg.mpr (by exact_mod_cast min_le_left j b))

theorem compareExpP (b : ℕ) (hb : 1 ≤ b) (s : ℝ) (hs : 0 < s) :
    1 - gFn b s ≤ Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) := by
  refine (relativeLossP b hb s hs).trans (mul_le_of_le_one_right (by positivity) ?_)
  have pos : 0 < (b:ℝ) := by positivity
  apply sub_le_self
  unfold gFn
  apply div_nonneg _ pos.le
  refine mul_nonneg (le_trans zero_le_one (le_max_right _ _)) ?_
  exact tsum_nonneg (fun k => mul_nonneg (nonnegP (by positivity) _) (by positivity))

theorem minimumP (b : ℕ) (hb : 1 ≤ b) (s : ℝ) (hs : 0 < s) : gFn b 1 ≤ gFn b s := by
  have z : 0 ≤ 1 - gFn b 1 := by rw [centerP b hb]; exact nonnegP (by positivity) _
  have e := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at e
  have le : Real.exp ((b:ℝ)*(1 - 1/s - Real.log s)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [one_div]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith [(relativeLossP _ hb _ hs).trans (mul_le_of_le_one_left z le)]

-- [REPAIR] PROOF_COMPLETION: L176 uses b as the positive integer capacity, as confirmed by g(b,s)=h(b/s,s) and L184–196. We prove monotonicity by a Poisson convolution. The large-s bound uses a threshold independent of b for each ε > 0, which makes the vanishing error in L179 and L210 explicit.
theorem prove_claim_1 : claim_1 := by
  have one : gFn 1 1 = 1 - Real.exp (-1) := by
    have e := centerP 1 le_rfl
    norm_num [poissonPMF] at e
    linarith
  refine ⟨monoP,minimumP,?_,one,?_,stirP,?_⟩
  · intro b hb s hs
    rw [← one]
    exact (monoP 1 zero_lt_one 1 b le_rfl hb).trans (minimumP b hb s hs)
  · intro ε h
    have pos : 1 < Real.exp (1/ε) := Real.one_lt_exp_iff.mpr (by positivity)
    refine ⟨Real.exp (1/ε),pos,?_⟩
    intro s hs b hb
    have sp := (Real.exp_pos _).trans hs
    have el := (Real.lt_log_iff_exp_lt sp).mpr hs
    have em := (div_lt_iff₀ h).mp el
    have ex : (b:ℝ)*(1 - 1/s - Real.log s) ≤ -(b:ℝ)*Real.log s*(1-ε) := by
      rw [show -(b:ℝ)*Real.log s*(1-ε) = b * (Real.log s*ε - Real.log s) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [show 0 ≤ 1/s by positivity]
    linarith [(compareExpP b hb s sp).trans (Real.exp_le_exp.mpr ex)]
  · intro b hb s hs h
    have ex := mul_le_mul_of_nonneg_left (smallLogP s hs h.le) (Nat.cast_nonneg (α := ℝ) b)
    rw [show (b:ℝ) * (-(1/(2*s))*(1-s)^2) = -((b:ℝ)/(2*s))*(1-s)^2 by ring] at ex
    linarith [(compareExpP b hb s hs).trans (Real.exp_le_exp.mpr ex)]

end Sub.S10961
