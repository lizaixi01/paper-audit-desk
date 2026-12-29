import Mathlib
import Audit.A10236
import Audit.A10236s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s38

open Audit.A10236

private noncomputable def mix {m : ℕ} (x y : Col m) := (avg x + avg y)/2
private noncomputable def normCol {m : ℕ} (x : Col m) (μ s : ℝ) : Col m := fun i => (x i - μ) / s
private noncomputable def sdVal {m : ℕ} (x y : Col m) := Real.sqrt (totalSS x y / (2*m-1))
private noncomputable def scoreO {m : ℕ} (x y : Col m) := ((m:ℝ)*avg x - (m:ℝ)*avg y)/sdVal x y
private noncomputable def poolVal {m : ℕ} (x y : Col m) := withinSS x y / ((m:ℝ)+m-2)
private noncomputable def scoreT {m : ℕ} (x y : Col m) :=
  (avg x - avg y) / Real.sqrt (poolVal x y * ((1:ℝ)/m+1/m))

private theorem avgNorm {m : ℕ} (mp : 0 < (m:ℝ)) (x : Col m) (μ s : ℝ) :
    avg (normCol x μ s) = (avg x - μ) / s := by
  simp only [avg,normCol,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [div_right_comm,sub_div,mul_div_cancel_left₀ _ mp.ne']

private theorem sumNorm {m : ℕ} (x : Col m) (μ s t : ℝ) :
    (∑ i, (normCol x μ s i - (t-μ)/s)^2) = (∑ i, (x i-t)^2)/s^2 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [normCol,← sub_div,sub_sub_sub_cancel_right,div_pow]

private theorem ssPositive {m : ℕ} (mp : 0 < (m:ℝ)) (x y : Col m)
    (hw : 0 < withinSS x y) : 0 < totalSS x y := by
  by_contra! bad
  have van (v : Col m) (h : (∑ i, (v i - mix x y)^2) ≤ 0) :
      (∑ i, (v i - avg v)^2) = 0 := by
    have z := le_antisymm h (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have e : ∀ i, v i = mix x y := by
      intro i
      have a := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i - mix x y))).mp z i (Finset.mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp a)
    have u : avg v = mix x y := by
      simp [avg,e,mul_div_cancel_left₀ _ mp.ne']
    simp [u,e]
  change (∑ i, (x i - mix x y)^2) + (∑ i, (y i - mix x y)^2) ≤ 0 at bad
  have a := van x (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)) bad)
  have b := van y (le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)) bad)
  simp [withinSS,a,b] at hw

private theorem standardPair {m : ℕ} (hm : 2 ≤ m) (x y : Col m) (hw : 0 < withinSS x y) :
    ∃ X Y : Col m, mix X Y = 0 ∧ sdVal X Y = 1 ∧ 0 < poolVal X Y ∧
      (∀ b, omegaSquared X Y b = omegaSquared x y b) ∧ tSquared X Y = tSquared x y := by
  have m2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have pos : 0 < 2 * (m:ℝ) - 1 := by linarith
  have pt := ssPositive mp x y hw
  let μ := mix x y
  let s := sdVal x y
  have sp : 0 < s := Real.sqrt_pos.mpr (div_pos pt pos)
  have e : s^2 = totalSS x y / (2*m-1) := Real.sq_sqrt (div_pos pt pos).le
  let X := normCol x μ s
  let Y := normCol y μ s
  have ax : avg X = (avg x - μ)/s := avgNorm mp x μ s
  have ay : avg Y = (avg y - μ)/s := avgNorm mp y μ s
  have a : mix X Y = (mix x y - μ)/s := by unfold mix; rw [ax,ay];ring
  have t : totalSS X Y = totalSS x y/s^2 := by
    change (∑ i, (X i - mix X Y)^2) + (∑ i, (Y i - mix X Y)^2) = _
    rw [a,sumNorm,sumNorm,← add_div]
    rfl
  have w : withinSS X Y = withinSS x y/s^2 := by
    unfold withinSS
    rw [ax,ay,sumNorm,sumNorm,← add_div]
  have g : gapSq X Y = gapSq x y/s^2 := by
    unfold gapSq
    rw [ax,ay,← sub_div,sub_sub_sub_cancel_right,div_pow]
  refine ⟨X,Y, by rw [a,show mix x y = μ from rfl,sub_self,zero_div],?_,?_,?_,?_⟩
  · unfold sdVal
    rw [t,e,div_div_eq_mul_div, mul_div_cancel_left₀ _ pt.ne',div_self pos.ne',Real.sqrt_one]
  · unfold poolVal
    rw [w]
    exact div_pos (by positivity) (by linarith)
  · intro b
    unfold omegaSquared
    rw [g,t,← mul_div_assoc,div_div_div_cancel_right₀ (pow_ne_zero 2 sp.ne')]
  · unfold tSquared
    rw [g,w,← mul_div_assoc,div_div_div_cancel_right₀ (pow_ne_zero 2 sp.ne')]

private theorem mixMean {m : ℕ} (x y : Col m) :
    ((∑ i, x i) + (∑ i, y i)) / ((m:ℝ)+m) = mix x y := by
  simp only [mix,avg,← add_div,div_div]
  rw [← two_mul,mul_comm]

private theorem scoreRelations {m : ℕ} (hm : 2 ≤ m) (x y : Col m)
    (hw : 0 < poolVal x y) :
    0 < withinSS x y ∧
    scoreO x y ^ 2 = omegaSquared x y (2*m-1) ∧
    scoreT x y ^ 2 = tSquared x y ∧
    0 ≤ scoreO x y * scoreT x y := by
  have m2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have pos : 0 < 2 * (m:ℝ) - 1 := by linarith
  have pos' : 0 < (m:ℝ)+m-2 := by linarith
  have a : 0 < withinSS x y := (div_pos_iff_of_pos_right pos').mp hw
  have pt := ssPositive mp x y a
  have w : 0 < poolVal x y * (1/(m:ℝ)+1/(m:ℝ)) := by positivity
  refine ⟨a,?_,?_,?_⟩
  · unfold scoreO sdVal omegaSquared gapSq
    rw [← mul_sub,div_pow,mul_pow,Real.sq_sqrt (div_pos pt pos).le,div_div_eq_mul_div]
    ring
  · unfold scoreT tSquared gapSq
    rw [div_pow,Real.sq_sqrt w.le]
    apply (div_eq_div_iff w.ne' a.ne').mpr
    unfold poolVal
    have m1 : 0 < (m:ℝ)-1 := by linarith
    rw [show (m:ℝ)+m-2 = 2*((m:ℝ)-1) by ring]
    field_simp
    <;> ring
  · unfold scoreO scoreT
    rw [← mul_sub,div_mul_div_comm,mul_assoc,← sq]
    exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem scaleScore {m : ℕ} (x y : Col m) (b : ℝ) (h : 0 < 2*(m:ℝ)-1) :
    omegaSquared x y b = (b/(2*m-1)) * omegaSquared x y (2*m-1) := by
  unfold omegaSquared
  rw [← mul_div_assoc,← mul_assoc, mul_comm ((m:ℝ)^2) (2*m-1), ← mul_assoc,div_mul_cancel₀ _ h.ne',mul_comm b]

private theorem standardB {m : ℕ} (x y : Col m) :
    Audit.A10236s38.featureSd x y = sdVal x y := by
  unfold Audit.A10236s38.featureSd Audit.A10236s38.featureVar Audit.A10236s38.featureMean
  simp only [mixMean]
  rw [← two_mul]
  rfl

private theorem oB {m : ℕ} (x y : Col m) : Audit.A10236s38.omegaScore x y = scoreO x y := by
  rw [Audit.A10236s38.omegaScore,standardB]
  rfl

theorem solution : Audit.A10236.claim_38 ↔ Audit.A10236s38.claim_1 := by
  classical
  constructor
  · intro h m n p hm _ _ mn X Y _ _ w
    subst n
    let x (j : Fin p) : Col m := fun i => X i j
    let y (j : Fin p) : Col m := fun i => Y i j
    have r (j) := scoreRelations hm (x j) (y j) (w j)
    obtain ⟨c,hc,e⟩ := h m p hm x y (2*m-1) (.inr rfl) (fun j => (r j).1)
    refine ⟨c,hc.ne',?_⟩
    intro j
    rw [oB]
    change scoreO (x j) (y j) = c * scoreT (x j) (y j)
    obtain ⟨_,a,b,sgn⟩ := r j
    have q : scoreO (x j) (y j)^2 = (c * scoreT (x j) (y j))^2 := by
      rw [a,mul_pow,b,e]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with z|z
    · exact z
    · have nn := mul_nonneg hc.le sgn
      have zero : scoreO (x j) (y j) = 0 := by
        have nn' : 0 ≤ scoreO (x j) (y j) * (c * scoreT (x j) (y j)) := by
          rw [mul_left_comm];exact nn
        rw [show c * scoreT (x j) (y j) = -scoreO (x j) (y j) from (neg_eq_iff_eq_neg.mpr z).symm] at nn'
        nlinarith
      rw [zero] at z ⊢
      simpa using congrArg Neg.neg z
  · intro h m p hm x y b hb w
    by_cases hp : 0 < p
    · choose X Y μ σ v o t using fun j => standardPair hm (x j) (y j) (w j)
      obtain ⟨d,hd,e⟩ := h m m p hm hm hp rfl (fun i j => X j i) (fun i j => Y j i)
        (fun j => (mixMean (X j) (Y j)).trans (μ j))
        (fun j => (standardB (X j) (Y j)).trans (σ j)) v
      have h2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm
      have den : 0 < 2*(m:ℝ)-1 := by linarith
      have num : 0 < b := by rcases hb with h|h <;> linarith
      have pos := div_pos num den
      refine ⟨Real.sqrt (b/(2*m-1))*|d|,mul_pos (Real.sqrt_pos.mpr pos) (abs_pos.mpr hd),?_⟩
      intro j
      obtain ⟨_,a,q,_⟩ := scoreRelations hm (X j) (Y j) (v j)
      have E : scoreO (X j) (Y j) = d * scoreT (X j) (Y j) := (oB (X j) (Y j)).symm.trans (e j)
      rw [scaleScore _ _ _ den,← o j,← a,E,mul_pow,mul_pow,Real.sq_sqrt pos.le,sq_abs,q,t j,mul_assoc]
    · exact ⟨1,one_pos,fun j => by have := j.isLt;omega⟩

end Sub.S10236s38
