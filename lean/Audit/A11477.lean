import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Covariance

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11477

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

-- X j i is the entry of predictor j at observation i.
abbrev LVec (p : ℕ) := Fin p → ℝ

noncomputable def lGram {n p : ℕ} (X : Fin p → LVec n) (j l : Fin p) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i, X j i * X l i

noncomputable def lScore {n p : ℕ} (X : Fin p → LVec n) (e : LVec n) : LVec p :=
  fun j => (n:ℝ)⁻¹ * ∑ i, X j i * e i

noncomputable def lQuad {p : ℕ} (C : Fin p → LVec p) (b : LVec p) :=
  ∑ j, ∑ l, C j l * b j * b l

def lPD {p : ℕ} (C : Fin p → LVec p) : Prop :=
  (∀ j l, C j l = C l j) ∧ ∀ b : LVec p, b ≠ 0 → 0 < lQuad C b

noncomputable def lCost {p : ℕ} (C : Fin p → LVec p) (b z : LVec p) (t : ℝ) (u : LVec p) :=
  lQuad C (u - b) - 2*(∑ j, z j * (u j - b j)) + t * ∑ j, |u j|

def lSol {p : ℕ} (F : LVec p → ℝ) (u : LVec p) : Prop := ∀ w, F u ≤ F w

noncomputable def lBest {p : ℕ} (F : LVec p → ℝ) : LVec p := Classical.epsilon (lSol F)

noncomputable def lCount {p : ℕ} (u : LVec p) : ℝ :=
  ((Finset.univ.filter fun j => u j ≠ 0).card : ℝ)

noncomputable def lNoise (n : ℕ) (v : ℝ≥0) : Measure (LVec n) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 v

noncomputable def lC : Fin 3 → LVec 3 :=
  ![![1,0,1/2], ![0,1,1/2], ![1/2,1/2,1]]

noncomputable def lB : LVec 3 := ![5,4,0]

noncomputable def lV (z : LVec 3) := z 2 - (z 0 + z 1)/2

def lDcons (k : ℕ) (a : LVec 3) (f : ℕ → LVec 3) (i : ℕ) : LVec 3 :=
  if i < k then a else f (i-k)

lemma lDconsSum (k m : ℕ) (a : LVec 3) (f : ℕ → LVec 3) (F : LVec 3 → ℝ) :
    ∑ i ∈ Finset.range (k+m), F (lDcons k a f i) =
      k * F a + ∑ i ∈ Finset.range m, F (f i) := by
  rw [Finset.sum_range_add]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => F a)
      (by intro i hi; simp [lDcons, Finset.mem_range.mp hi])]
    simp
  · simp [lDcons]

-- Four blocks of k identical rows followed by zero rows.
noncomputable def lDrow (k : ℕ) (s : ℝ) : ℕ → LVec 3 :=
  lDcons k ![s,0,s] (lDcons k ![-s,0,0] (lDcons k ![0,s,0]
    (lDcons k ![0,-s,-s] (fun _ => 0))))

lemma lDsum {n k : ℕ} (h : 4*k ≤ n) (s : ℝ) (F : LVec 3 → ℝ) (hF : F 0 = 0) :
    ∑ i : Fin n, F (lDrow k s i) =
      k * (F ![s,0,s] + (F ![-s,0,0] + (F ![0,s,0] + F ![0,-s,-s]))) := by
  rw [← Finset.sum_range (fun i => F (lDrow k s i)),
    show n = k+(k+(k+(k+(n-4*k)))) by omega]
  simp only [lDrow, lDconsSum, hF, Finset.sum_const_zero, add_zero, mul_add]

lemma lDgramVal (s : ℝ) (j l : Fin 3) :
    let F := fun x : LVec 3 => x j * x l
    F ![s,0,s] + (F ![-s,0,0] + (F ![0,s,0] + F ![0,-s,-s])) =
      2 * s^2 * lC j l := by
  fin_cases j <;> fin_cases l <;> norm_num [lC] <;> ring

noncomputable def lX (n : ℕ) : Fin 3 → LVec n :=
  fun j i => lDrow (n/4) (Real.sqrt (n / (2 * ((n/4 : ℕ) : ℝ)))) i j

lemma lDesign {n : ℕ} (hn : 8 ≤ n) : lGram (lX n) = lC ∧
    (∀ j, ∑ i, lX n j i = 0) ∧ (∀ j i, |lX n j i| ≤ 2) := by
  let k := n/4
  let s := Real.sqrt (n / (2 * (k : ℝ)))
  have h : 4*k ≤ n := by unfold k; omega
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by unfold k; omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨?_, ?_, ?_⟩
  · funext j l
    unfold lGram lX
    rw [lDsum h s (fun x => x j * x l) (by simp), lDgramVal]
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · intro j
    unfold lX
    rw [lDsum h s (fun x => x j) rfl]
    fin_cases j <;> simp
  · have hs : |s| ≤ 2 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by norm_num),
        div_le_iff₀ (by positivity)]
      have hk' : (n : ℝ) ≤ 8*k := by
        exact_mod_cast (show n ≤ 8*k by unfold k; omega)
      linarith
    intro j i
    change |lDrow k s i j| ≤ 2
    unfold lDrow lDcons
    split_ifs <;> fin_cases j <;> simp [hs]

lemma lQuad3 (b : LVec 3) :
    lQuad lC b = (b 0 + b 2/2)^2 + (b 1 + b 2/2)^2 + (b 2)^2/2 := by
  simp [lQuad, lC, Fin.sum_univ_three]
  ring

lemma lPositive : lPD lC := by
  constructor
  · intro j l
    fin_cases j <;> fin_cases l <;> rfl
  intro b hb
  rw [lQuad3]
  by_cases h : b 2 = 0
  · rw [h]
    by_cases h0 : b 0 = 0
    · have h1 : b 1 ≠ 0 := by
        intro he
        apply hb
        funext i
        fin_cases i
        · exact h0
        · exact he
        · exact h
      simpa [h0] using sq_pos_of_ne_zero h1
    simp only [zero_div, add_zero]
    positivity
  positivity

noncomputable def lCand (z : LVec 3) (t w : ℝ) : LVec 3 :=
  ![5 + z 0 - t/2 - w, 4 + z 1 - t/2 - w, 2*w]

-- The excess of the penalty over a linear lower bound.
noncomputable def lRem (z : LVec 3) (t w : ℝ) (x : LVec 3) :=
  t*((|x 0| - x 0) + (|x 1| - x 1)) +
    (t*|x 2| - (t + 2*(lV z - w))*x 2)

lemma lGap (z x : LVec 3) (t w : ℝ) :
    lCost lC lB z t x + lRem z t w (lCand z t w) =
      lCost lC lB z t (lCand z t w) + lQuad lC (x - lCand z t w) + lRem z t w x := by
  simp only [lCost, lQuad3, Fin.sum_univ_three, Pi.sub_apply]
  simp [lB, lRem, lCand, lV]
  ring

lemma lCandMin (z : LVec 3) (t w : ℝ) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (h0 : 0 < lCand z t w 0) (h1 : 0 < lCand z t w 1)
    (hlo : 0 ≤ t + 2*(lV z - w)) (hhi : lV z ≤ w) (hc : (lV z - w)*w = 0) :
    ∀ b, lSol (lCost lC lB z t) b ↔ b = lCand z t w := by
  let u := lCand z t w
  have he : lRem z t w (lCand z t w) = 0 := by
    rw [lRem, abs_of_pos h0, abs_of_pos h1, show lCand z t w 2 = 2*w from rfl,
        abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw)]
    linarith only [hc]
  have strict (x : LVec 3) (hne : x ≠ u) :
      lCost lC lB z t u < lCost lC lB z t x := by
    have hr : 0 ≤ lRem z t w x := by
      refine add_nonneg (mul_nonneg ht (add_nonneg (sub_nonneg.mpr (le_abs_self _))
        (sub_nonneg.mpr (le_abs_self _)))) (sub_nonneg.mpr ?_)
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) hlo).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hhi]) (abs_nonneg _))
    have hg := lGap z x t w
    have hq := lPositive.2 (x - lCand z t w) (sub_ne_zero.mpr hne)
    unfold u
    linarith only [he, hr, hg, hq]
  intro b
  constructor
  · intro hb
    by_contra h
    exact (strict b h).not_ge (hb u)
  rintro rfl x
  by_cases hx : x = u
  · exact le_of_eq (congrArg (lCost lC lB z t) hx.symm)
  exact (strict x hx).le

lemma lPop (t : ℝ) (ht : |t-2| < 1) :
    ∃ u : LVec 3, (∀ b, lSol (lCost lC lB 0 t) b ↔ b = u) ∧
      0 < u 0 ∧ 0 < u 1 ∧ u 2 = 0 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have h0 : 0 < lCand 0 t 0 0 := by simp [lCand]; linarith
  have h1 : 0 < lCand 0 t 0 1 := by simp [lCand]; linarith
  refine ⟨lCand 0 t 0, lCandMin 0 t 0 (by linarith) le_rfl h0 h1 ?_ ?_ ?_,
    h0, h1, by simp [lCand]⟩
  · simp [lV]
    linarith
  · simp [lV]
  · exact mul_zero _

lemma lSample (z : LVec 3) (hz : ∀ j, |z j| ≤ 1/3) :
    lCount (lBest (lCost lC lB z 2)) = if 0 < lV z then 3 else 2 := by
  obtain ⟨ha, ha'⟩ := abs_le.mp (hz 0)
  obtain ⟨hb, hb'⟩ := abs_le.mp (hz 1)
  obtain ⟨hd, hd'⟩ := abs_le.mp (hz 2)
  let w := max (lV z) 0
  have hw : 0 ≤ w := le_max_right _ _
  have hw' : w ≤ 2/3 := max_le (by unfold lV; linarith) (by norm_num)
  have h0 : 0 < lCand z 2 w 0 := by simp [lCand]; linarith
  have h1 : 0 < lCand z 2 w 1 := by simp [lCand]; linarith
  have hlo : 0 ≤ 2 + 2*(lV z - w) := by
    unfold w
    rcases le_total (lV z) 0 with h | h
    · rw [max_eq_right h]
      unfold lV
      linarith
    rw [max_eq_left h]
    linarith
  have hc : (lV z - w)*w = 0 := by
    unfold w
    rcases le_total (lV z) 0 with h | h
    · rw [max_eq_right h, mul_zero]
    rw [max_eq_left h, sub_self, zero_mul]
  have sol := lCandMin z 2 w (by norm_num) hw h0 h1 hlo (le_max_left _ _) hc
  have ex : ∃ b, lSol (lCost lC lB z 2) b := ⟨_, (sol _).mpr rfl⟩
  rw [(sol (lBest (lCost lC lB z 2))).mp (Classical.epsilon_spec ex), lCount, Finset.card_filter,
    Fin.sum_univ_three, ite_eq_left h0.ne', ite_eq_left h1.ne']
  by_cases hv : 0 < lV z
  · have hp : 0 < w := hv.trans_le (le_max_left _ _)
    have h2 : lCand z 2 w 2 ≠ 0 := mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp.ne'
    rw [ite_eq_left h2, ite_eq_left hv]
    norm_num
  have h2 : lCand z 2 w 2 = 0 := by simp [lCand, w, max_eq_right (not_lt.mp hv)]
  rw [ite_eq_right (not_not.mpr h2), ite_eq_right hv]
  norm_num

noncomputable def lFit {n p : ℕ} (X : Fin p → LVec n) (b : LVec p) : LVec n :=
  fun i => ∑ j, X j i * b j

noncomputable def lRSS {n p : ℕ} (X : Fin p → LVec n) (y : LVec n) (lam : ℝ)
    (b : LVec p) : ℝ :=
  (∑ i, (y i - lFit X b i)^2) + lam * ∑ j, |b j|

-- Expand the residual sum of squares around the true coefficients.
lemma lLoss {n p : ℕ} (hn : 0 < n) (X : Fin p → LVec n) (β : LVec p)
    (e : LVec n) (lam : ℝ) (u : LVec p) :
    lRSS X (lFit X β + e) lam u =
      (n:ℝ) * lCost (lGram X) β (lScore X e) (lam / (n:ℝ)) u + ∑ i, (e i)^2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hscore (v : LVec n) :
      (∑ i, lFit X (u - β) i * v i) =
        (n:ℝ) * ∑ j, lScore X v j * (u - β) j := by
    simp only [lFit, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold lScore
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn', one_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hquad : (∑ i, lFit X (u - β) i ^ 2) =
      (n:ℝ) * lQuad (lGram X) (u - β) := by
    simp only [sq, hscore, lQuad]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lScore, lFit, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [lGram, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrow (i : Fin n) : ((lFit X β + e) i - lFit X u i)^2 =
      lFit X (u - β) i ^ 2 - 2 * (lFit X (u - β) i * e i) + (e i)^2 := by
    simp only [Pi.add_apply, lFit, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  unfold lRSS lCost
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hquad, hscore, Pi.sub_apply]
  field_simp
  ring

-- The entire minimizer predicate is preserved, including ties.
lemma lSame {n p : ℕ} (hn : 0 < n) (X : Fin p → LVec n) (β : LVec p)
    (e : LVec n) (lam : ℝ) :
    lBest (lRSS X (lFit X β + e) lam) =
      lBest (lCost (lGram X) β (lScore X e) (lam / (n:ℝ))) := by
  have hn' : 0 < (n:ℝ) := by positivity
  unfold lBest
  apply congrArg Classical.epsilon
  funext u
  apply propext
  simp only [lSol, lLoss hn, add_le_add_iff_right, mul_le_mul_iff_right₀ hn']

lemma lAttain {n p : ℕ} (X : Fin p → LVec n) (y : LVec n) (lam : ℝ)
    (hl : 0 < lam) : lSol (lRSS X y lam) (lBest (lRSS X y lam)) := by
  let F := lRSS X y lam
  let r : LVec p := fun _ => F 0 / lam
  have box (b : LVec p) (h : F b ≤ F 0) : b ∈ Set.Icc (-r) r := by
    have hj (j : Fin p) : |b j| ≤ F 0 / lam := by
      apply le_div_iff₀ hl |>.mpr
      rw [mul_comm]
      refine le_trans ?_ h
      exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun k => |b k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) hl.le).trans
          (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact ⟨fun j => (abs_le.mp (hj j)).1, fun j => (abs_le.mp (hj j)).2⟩
  have hc : Continuous F := by unfold F lRSS lFit; fun_prop
  have hz := box 0 le_rfl
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩ hc.continuousOn
  apply Classical.epsilon_spec
  refine ⟨u, fun b => ?_⟩
  rcases le_total (F b) (F 0) with h | h
  · exact hu (box b h)
  exact (hu hz).trans h

lemma lUnique {n p : ℕ} {X : Fin p → LVec n} {y : LVec n} {lam : ℝ}
    (hl : 0 ≤ lam) (hd : lPD (lGram X)) {u v : LVec p}
    (hu : lSol (lRSS X y lam) u) (hv : lSol (lRSS X y lam) v) : u = v := by
  by_contra h
  have hp := hd.2 _ (sub_ne_zero.mpr h)
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp [lQuad, lGram] at hp)
  have he := lLoss hn X v 0 0 u
  simp [lRSS, lCost, lScore] at he
  let m : LVec p := fun j => (u j + v j)/2
  let R (b : LVec p) := ∑ i, (y i - lFit X b i)^2
  have hs : 4*R m + (∑ i, (lFit X v i - lFit X u i)^2) = 2*R u + 2*R v := by
    simp only [R, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [m, lFit, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  have ht : 2*(∑ j, |m j|) ≤ (∑ j, |u j|) + ∑ j, |v j| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [m, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [abs_add_le (u j) (v j)]
  have hm := add_le_add (hu m) (hv m)
  unfold lRSS at hm
  unfold R at hs
  linarith only [hm, hs, he, mul_le_mul_of_nonneg_left ht hl,
    mul_pos (show 0 < (n:ℝ) by positivity) hp]

lemma lNoiseLaw {n : ℕ} (a : LVec n) :
    ∃ v : ℝ≥0, (v : ℝ) = ((n:ℝ)⁻¹)^2 * (∑ i, (a i)^2) ∧
      HasLaw (fun e : LVec n => (n:ℝ)⁻¹ * ∑ i, a i * e i) (gaussianReal 0 v) (lNoise n 1) := by
  let V (i : Fin n) : ℝ≥0 := ⟨(a i)^2, sq_nonneg _⟩
  let X (i : Fin n) (e : LVec n) := a i * e i
  have hi : iIndepFun X (lNoise n 1) :=
    iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1)
      (X := fun i x => a i * x) (by intro i; fun_prop)
  have hx (i : Fin n) : HasLaw (X i) (gaussianReal 0 (V i)) (lNoise n 1) := by
    simpa only [mul_zero, mul_one] using! gaussianReal_const_mul
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).hasLaw (a i)
  have hs : HasLaw (fun e => ∑ i, X i e) (gaussianReal 0 (∑ i, V i)) (lNoise n 1) := by
    refine ⟨Finset.aemeasurable_fun_sum _ fun i _ => (hx i).aemeasurable, ?_⟩
    unfold lNoise at *
    refine Measure.ext_of_charFun ?_
    rw [hi.charFun_map_fun_sum_eq_prod (fun i => (hx i).aemeasurable)]
    funext t
    simp only [Finset.prod_apply, fun i => (hx i).map_eq, charFun_gaussianReal, ← Complex.exp_sum,
      Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sum, Complex.ofReal_sum,
      Finset.sum_mul, Finset.sum_div, Finset.sum_neg_distrib]
  refine ⟨NNReal.mk (((n:ℝ)⁻¹)^2) (sq_nonneg _) * ∑ i, V i, ?_, ?_⟩
  · rw [NNReal.coe_mul, NNReal.coe_sum]
    rfl
  simpa only [mul_zero] using! gaussianReal_const_mul hs (n:ℝ)⁻¹

lemma lNoiseTail {n : ℕ} (hn : 108 ≤ n) (a : LVec n) (ha : (∑ i, (a i)^2) = n) :
    (lNoise n 1).real {e | 1/3 < |(n:ℝ)⁻¹ * ∑ i, a i * e i|} ≤ 9 / (n:ℝ) := by
  obtain ⟨v,hv,h⟩ := lNoiseLaw a
  rw [h.measureReal_eq (p := fun x => 1/3 < |x|) (measurableSet_lt measurable_const continuous_abs.measurable)]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := meas_ge_le_variance_div_sq
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)) (c := 1/3) (by norm_num)
  simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero] at ht
  rw [hv, ha, show ((n:ℝ)⁻¹)^2 * n / (1/3 : ℝ)^2 = 9 / n by field_simp; ring] at ht
  rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ 9 / (n:ℝ) by positivity)]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono ?_).trans ht)
  exact fun x hx => (show 1/3 < |x| from hx).le

lemma lNoiseSign {n : ℕ} (hn : 108 ≤ n) (a : LVec n) (ha : (∑ i, (a i)^2) = (n:ℝ)/2) :
    (lNoise n 1).real {e | 0 < (n:ℝ)⁻¹ * ∑ i, a i * e i} = 1/2 := by
  obtain ⟨v,hv,h⟩ := lNoiseLaw a
  rw [h.measureReal_eq (p := fun x => 0 < x) measurableSet_Ioi]
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnz : v ≠ 0 := by
    have : 0 < (v:ℝ) := by rw [hv, ha]; positivity
    exact ne_of_gt (show 0 < v from this)
  have := nullSingletonClass_gaussianReal (μ := 0) hnz
  have hneg : HasLaw (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hs := hneg.measureReal_eq (p := fun x => 0 < x) measurableSet_Ioi
  simp only [neg_pos] at hs
  change (gaussianReal 0 v).real (Set.Iio 0) = (gaussianReal 0 v).real (Set.Ioi 0) at hs
  have ht := probReal_add_probReal_compl (μ := gaussianReal 0 v) (s := Set.Ioi 0) measurableSet_Ioi
  rw [Set.compl_Ioi, ← measureReal_congr Iio_ae_eq_Iic, hs] at ht
  change (gaussianReal 0 v).real (Set.Ioi 0) = 1/2
  linarith

-- One side of the residual sign split stays far from any fixed count.
lemma lProbGap {n : ℕ} (hn : 108 ≤ n) (X : Fin 3 → LVec n) (hX : lGram X = lC) (d : ℝ) :
    (1:ℝ)/4 ≤ (lNoise n 1).real {e | 1/3 < |lCount (lBest (lCost lC lB (lScore X e) 2)) - d|} := by
  have h108 : (108:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hdot (j k : Fin 3) : (∑ i, X j i * X k i) = n * lC j k := by
    rw [← hX, lGram, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  let a : LVec n := fun i => X 2 i - (X 0 i + X 1 i)/2
  have ha : (∑ i, (a i)^2) = (n:ℝ)/2 := by
    calc
      _ = (∑ i, X 2 i * X 2 i) - ((∑ i, X 0 i * X 2 i) + (∑ i, X 1 i * X 2 i)) +
          ((∑ i, X 0 i * X 0 i) + 2*(∑ i, X 0 i * X 1 i) + (∑ i, X 1 i * X 1 i))/4 := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp [a]; ring
      _ = _ := by simp only [hdot]; norm_num [lC]; ring
  have hv (e : LVec n) : lV (lScore X e) = (n:ℝ)⁻¹ * ∑ i, a i * e i := by
    simp only [a, lV, lScore, sub_mul, div_mul_eq_mul_div, add_mul,
      Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  let μ := lNoise n 1
  let : IsProbabilityMeasure μ := by unfold μ lNoise; infer_instance
  let S : Set (LVec n) := {e | 0 < lV (lScore X e)}
  have hs : μ.real S = 1/2 := by simpa only [S, hv] using lNoiseSign hn a ha
  let E := if d ≤ 5/2 then S else Sᶜ
  have he : 1/2 ≤ μ.real E := by
    unfold E
    split
    · exact hs.ge
    have hu := measureReal_union_le (μ := μ) S Sᶜ
    rw [Set.union_compl_self, probReal_univ, hs] at hu
    linarith
  let T (j : Fin 3) : Set (LVec n) := {e | 1/3 < |lScore X e j|}
  have ht (j : Fin 3) : μ.real (T j) ≤ 1/12 := by
    have hj : (∑ i, (X j i)^2) = n := by
      simp only [sq, hdot]
      fin_cases j <;> norm_num [lC]
    exact (lNoiseTail hn (X j) hj).trans ((div_le_iff₀ hp).mpr (by linarith))
  let U := T 0 ∪ T 1 ∪ T 2
  have hu : μ.real U ≤ 1/4 := by
    refine (measureReal_union_le _ _).trans ?_
    linarith only [measureReal_union_le (μ := μ) (T 0) (T 1), ht 0, ht 1, ht 2]
  let A : Set (LVec n) := {e | 1/3 < |lCount (lBest (lCost lC lB (lScore X e) 2)) - d|}
  have sub : E ⊆ U ∪ A := by
    intro e h
    by_cases hU : e ∈ U
    · exact Or.inl hU
    right
    have hz (j : Fin 3) : |lScore X e j| ≤ 1/3 := by
      apply le_of_not_gt
      intro hj
      apply hU
      fin_cases j
      · exact Or.inl (Or.inl hj)
      · exact Or.inl (Or.inr hj)
      · exact Or.inr hj
    change 1/3 < |lCount (lBest (lCost lC lB (lScore X e) 2)) - d|
    rw [lSample _ hz]
    by_cases hd : d ≤ 5/2
    · rw [show E = S from ite_eq_left hd] at h
      rw [ite_eq_left (show 0 < lV (lScore X e) from h)]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    rw [show E = Sᶜ from ite_eq_right hd] at h
    rw [ite_eq_right (show ¬ 0 < lV (lScore X e) from h)]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  have hbound := he.trans ((measureReal_mono sub).trans (measureReal_union_le U A))
  change 1/4 ≤ μ.real A
  linarith only [hu, hbound]

-- Equation (1.2) with y = Xβ + e and v = σ².
noncomputable def lDf {p n : ℕ} (β : LVec p) (v : ℝ≥0) (X : Fin p → LVec n) (lam : ℝ) :=
  let y := fun e : LVec n => lFit X β + e
  ∑ i, covariance (fun e => lFit X (lBest (lRSS X (y e) lam)) i)
    (fun e => y e i) (lNoise n v) / (v:ℝ)

-- [REPAIR] TYPO_FIX: in L181-182 negative means x < 0. Positive and
-- negative index sets encode the sign vector, zeros included.
-- L190-205 and L290-292 apply to the population problem (2.8).
def lNoKnot {p : ℕ} (C : Fin p → LVec p) (β : LVec p) (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ P N : Set (Fin p), ∀ r : ℝ, 0 ≤ r → |r - t| < δ →
    ∃ u : LVec p, (∀ b, lSol (lCost C β 0 r) b ↔ b = u) ∧
      ∀ j, (0 < u j ↔ j ∈ P) ∧ (u j < 0 ↔ j ∈ N)

lemma lStable : lNoKnot lC lB 2 := by
  refine ⟨1, by norm_num, {0,1}, ∅, ?_⟩
  intro r _ hr
  obtain ⟨u, hu, a, b, c⟩ := lPop r hr
  refine ⟨u, hu, ?_⟩
  intro j
  fin_cases j <;> simp [a, b, c, not_lt_of_ge a.le, not_lt_of_ge b.le]

-- The estimate in L213-215, using (1.1) without any normalization change.
noncomputable def lEstimate {p n : ℕ} (X : Fin p → LVec n) (β : LVec p) (lam : ℝ) (e : LVec n) :=
  lCount (lBest (lRSS X (lFit X β + e) lam))

-- No deterministic centering at all, even if it varies with n.
lemma lAnyCenter {n : ℕ} (hn : 108 ≤ n) (d : ℝ) :
    (1:ℝ)/4 ≤ (lNoise n 1).real {e | 1/3 < |lEstimate (lX n) lB (2*n) e - d|} := by
  have hn' : 0 < n := by omega
  have hx := (lDesign (n := n) (by omega)).1
  have he : (2:ℝ)*n / n = 2 := mul_div_cancel_right₀ _ (by positivity)
  simp only [lEstimate, lSame hn', hx, he]
  exact lProbGap hn _ hx d

-- [REPAIR] IMPLICIT_GUARD: v > 0 as in (1.2), p positive and fixed. Full rank
-- and standardization (L30-32) apply eventually, since n < p precludes full rank.
-- Use centered columns of empirical second moment one and responses per L280-282.
-- [REPAIR] IMPLICIT_GUARD: condition on the fixed design X n at each sample
-- size as in L71-72, L280-283. The first n errors of a common iid sequence
-- give exactly the same marginal event probabilities used here.
def claim_1 : Prop :=
  ∀ (p : ℕ) (β : LVec p) (v : ℝ≥0) (X : ∀ n : ℕ, Fin p → LVec n)
    (C : Fin p → LVec p) (lam : ℕ → ℝ) (t : ℝ),
    0 < p → 0 < v → lPD C →
    (∀ᶠ n in atTop, lPD (lGram (X n)) ∧
      (∀ j, ∑ i, X n j i = 0) ∧ (∀ j, lGram (X n) j j = 1)) →
    (∀ j k, Tendsto (fun n => lGram (X n) j k) atTop (𝓝 (C j k))) →
    (∀ n, 0 ≤ lam n) → Tendsto (fun n => lam n / n) atTop (𝓝 t) →
    0 < t → lNoKnot C β t →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (lNoise n v).real {e | ε < |lEstimate (X n) β (lam n) e - lDf β v (X n) (lam n)|})
      atTop (𝓝 0)

theorem refute_claim_1 : ¬claim_1 := by
  intro h
  have hX : ∀ᶠ n : ℕ in atTop, lPD (lGram (lX n)) ∧
      (∀ j, ∑ i, lX n j i = 0) ∧ (∀ j, lGram (lX n) j j = 1) := by
    filter_upwards [eventually_ge_atTop 8] with n hn
    obtain ⟨hg,hc,_⟩ := lDesign hn
    rw [hg]
    exact ⟨lPositive,hc,by intro j; fin_cases j <;> rfl⟩
  have hC (j k : Fin 3) : Tendsto (fun n => lGram (lX n) j k) atTop (𝓝 (lC j k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 8] with n hn
    exact congrArg (fun M : Fin 3 → LVec 3 => M j k) (lDesign hn).1.symm
  have ht : Tendsto (fun n : ℕ => (2:ℝ)*n / n) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ _ (show (n:ℝ) ≠ 0 by positivity)).symm
  have htend := h 3 lB 1 lX lC (fun n => 2*n) 2 (by norm_num) (by norm_num)
    lPositive hX hC (by intro n; positivity) ht (by norm_num) lStable (1/3) (by norm_num)
  obtain ⟨n,hn,hl⟩ := ((eventually_ge_atTop (108:ℕ)).and
    (htend.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))).exists
  exact (not_lt_of_ge (lAnyCenter hn (lDf lB 1 (lX n) (2*n)))) hl

end Audit.A11477
