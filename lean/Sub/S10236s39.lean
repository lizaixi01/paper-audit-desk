import Mathlib
import Audit.A10236
import Audit.A10236s39

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10236s39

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

open Audit.A10236s39

private theorem pairBridge {m p : ℕ} (hm : 2 ≤ m) (X Y : Fin m → Fin p → ℝ)
    (w : NondegeneratePooled X Y) (j k : Fin p) :
    (|sisOmega X Y j| ≤ |sisOmega X Y k| ↔ |twoSampleT X Y j| ≤ |twoSampleT X Y k|) ↔
    (omegaSquared (fun i => X i j) (fun i => Y i j) (2*m-1) ≤
     omegaSquared (fun i => X i k) (fun i => Y i k) (2*m-1) ↔
     tSquared (fun i => X i j) (fun i => Y i j) ≤ tSquared (fun i => X i k) (fun i => Y i k)) := by
  let x (l : Fin p) : Col m := fun i => X i l
  let y (l : Fin p) : Col m := fun i => Y i l
  have os (l) : sisOmega X Y l ^2 = omegaSquared (x l) (y l) (2*m-1) := by
    have e : sisOmega X Y l = scoreO (x l) (y l) := by
      unfold sisOmega featureSD overallMean
      simp only [mixMean]
      rw [← two_mul]
      rfl
    rw [e]
    exact (scoreRelations hm (x l) (y l) (w l)).2.1
  have ts (l) : twoSampleT X Y l ^2 = tSquared (x l) (y l) := by
    have e : twoSampleT X Y l = scoreT (x l) (y l) := by
      rw [twoSampleT,← Real.sqrt_mul (w l).le]
      rfl
    rw [e]
    exact (scoreRelations hm (x l) (y l) (w l)).2.2.1
  rw [← sq_le_sq,← sq_le_sq,os,os,ts,ts]

theorem solution : Audit.A10236.claim_39 ↔ Audit.A10236s39.claim_1 := by
  classical
  constructor
  · intro h m n p X Y hm _ mn _ w
    subst n
    have relation (j k : Fin p) : |sisOmega X Y j| ≤ |sisOmega X Y k| ↔
        |twoSampleT X Y j| ≤ |twoSampleT X Y k| :=
      (pairBridge hm X Y w j k).mpr <| h m hm _ _ _ _ _ (.inr rfl)
        (scoreRelations hm (fun i => X i j) (fun i => Y i j) (w j)).1
        (scoreRelations hm (fun i => X i k) (fun i => Y i k) (w k)).1
    refine ⟨relation,?_⟩
    intro d S
    simp only [Audit.A10236s39.IsTop,absScore,relation]
  · intro h m hm x y z w b hb hw hv
    obtain ⟨A,B,aμ,aσ,av,ao,at'⟩ := standardPair hm x y hw
    obtain ⟨C,D,cμ,cσ,cv,co,ct⟩ := standardPair hm z w hv
    let X (i : Fin m) (l : Fin 2) : ℝ := if l = 0 then A i else C i
    let Y (i : Fin m) (l : Fin 2) : ℝ := if l = 0 then B i else D i
    have st : Standardized X Y := by
      intro l
      unfold featureSD overallMean
      simp only [mixMean]
      rw [← two_mul]
      fin_cases l
      · exact ⟨aμ,aσ⟩
      · exact ⟨cμ,cσ⟩
    have v : NondegeneratePooled X Y := by
      intro l
      fin_cases l
      · exact av
      · exact cv
    have e := (pairBridge hm X Y v 0 1).mp ((h m m 2 X Y hm hm rfl st v).1 0 1)
    change (omegaSquared A B (2*m-1) ≤ omegaSquared C D (2*m-1) ↔ tSquared A B ≤ tSquared C D) at e
    rw [ao,co,at',ct] at e
    have h2 : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    have den : 0 < 2*(m:ℝ)-1 := by linarith
    have num : 0 < b := by rcases hb with h|h <;> linarith
    rwa [scaleScore x y b den,scaleScore z w b den,mul_le_mul_iff_right₀ (div_pos num den)]

end Sub.S10236s39
