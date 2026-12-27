import Audit.A4061
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Continuity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9942

open Audit.A4061 Finset
open scoped Classical BigOperators
variable {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}

theorem dotSym (a b : lsrV n) : lsrDot a b = lsrDot b a := by
  simp only [lsrDot, mul_comm]

theorem dotMix (X : lsrX n m) (A : lsrA m) (g : lsrV m) (v : lsrV n) :
    lsrDot (lsrMix X A g) v = ∑ j ∈ A, g j * lsrDot (X j) v := by
  simp only [lsrMix, lsrDot, sum_mul, mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem lossNN (a : lsrV n) : 0 ≤ lsrLoss a :=
  sum_nonneg (s := univ) (f := fun i => a i * a i) fun _ _ => mul_self_nonneg _

theorem lossEq {a : lsrV n} (h : lsrLoss a = 0) : a = 0 := by
  funext j
  have e := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => a i * a i) (fun i _ => mul_self_nonneg _)).mp h j (mem_univ j)
  exact (mul_self_eq_zero.mp e)

-- The residual gap and full rank give optimality and uniqueness for a tight budget or the OLS point.
theorem errId (y a v : lsrV n) :
    lsrLoss (y-v) = lsrLoss (y-a) + lsrLoss (v-a)
      + 2*(lsrDot a (y-a) - lsrDot v (y-a)) := by
  simp only [lsrLoss,lsrDot, Pi.sub_apply, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

structure KKT (X : lsrX n m) (y : lsrV n) (b : lsrV m) (C : ℝ) : Prop where
  nn : 0 ≤ C
  dual : ∀ j, |lsrCorr X (y - lsrFit X b) j| ≤ C
  eq : ∀ j, b j * lsrCorr X (y - lsrFit X b) j = |b j| * C

theorem optimal {b : lsrV m} {C t : ℝ} (h : KKT X y b C)
    (ht : lsrL b ≤ t) (bind : t*C = lsrL b*C) (full : lsrFull X) :
    lsrLasso X y t b ∧ ∀ p, lsrLasso X y t p → p = b := by
  have gap (p : lsrV m) (hp : lsrL p ≤ t) :
      lsrLoss (y-lsrFit X b) + lsrLoss (lsrFit X p-lsrFit X b) ≤ lsrLoss (y-lsrFit X p) := by
    rw [errId y (lsrFit X b) (lsrFit X p)]
    apply le_add_of_nonneg_right
    refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
    unfold lsrFit
    rw [dotMix X univ p, dotMix X univ b]
    change (∑ j, p j * lsrCorr X (y-lsrFit X b) j) ≤
      ∑ j, b j * lsrCorr X (y-lsrFit X b) j
    simp only [h.eq, ← sum_mul]
    apply le_trans _ (show t*C ≤ lsrL b*C from bind.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp h.nn)
    rw [lsrL,sum_mul]
    apply sum_le_sum
    intro j _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.dual j) (abs_nonneg _))
  constructor
  · exact ⟨ht, fun p hp => le_trans (le_add_of_nonneg_right (lossNN _)) (gap p hp)⟩
  · intro p hp
    have z := (gap p hp.1).trans (hp.2 b ht)
    have e := lossEq (le_antisymm (nonpos_of_add_le_right z) (lossNN _))
    exact funext fun j => full univ p b (sub_eq_zero.mp e) j (mem_univ _)

theorem cover {k : ℕ} (hk : k ≤ P.L) (run : lsrRun lsrMode.lasso X y P)
    (t : ℝ) (ht : 0 ≤ t) (he : t ≤ lsrL (P.b k)) :
    ∃ b, lsrAlong X y P b ∧ lsrL b = t := by
  induction k with
  | zero =>
    rw [run.1.1] at he
    simp [lsrL] at he
    have et := le_antisymm he ht
    by_cases h : 0 = P.L
    · refine ⟨_,Or.inl rfl,?_⟩
      rw [← h,run.1.1,et]
      simp [lsrL]
    have hl : 0 < P.L := by omega
    refine ⟨_,Or.inr ⟨0,hl,0,⟨le_rfl,(run.1.2.2 0 hl).2.1.le⟩,rfl⟩,?_⟩
    simp [run.1.1,lsrRay,lsrScale,lsrL,et]
  | succ k ih =>
    by_cases e : t ≤ lsrL (P.b k)
    · exact ih (by omega) e
    have hl : k < P.L := by omega
    obtain ⟨hp,step,_⟩ := (run.1.2.2 k hl).2
    let f := fun u => lsrL (lsrRay (P.b k) u (lsrDrift X y P k))
    have hc : Continuous f := by
      unfold f lsrL
      apply continuous_finsetSum
      intro j _
      simp only [lsrRay,lsrScale,Pi.add_apply]
      exact (continuous_const.add (continuous_id.mul continuous_const)).abs
    have hn : f 0 ≤ t := by
      simpa [f,lsrRay,lsrScale,lsrL] using (le_of_not_ge e)
    have hm : t ≤ f (P.t k) := by rw [step] at he; exact he
    obtain ⟨u,iu,eu⟩ := intermediate_value_Icc hp.le hc.continuousOn (show t ∈ Set.Icc (f 0) (f (P.t k)) from ⟨hn,hm⟩)
    exact ⟨_,Or.inr ⟨k,hl,u,iu,rfl⟩,eu⟩

-- Compare the two Gram solutions before normalizing the equiangular directions.
theorem dotSub (x a b : lsrV n) : lsrDot x (a-b) = lsrDot x a - lsrDot x b := by
  simp only [lsrDot,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem dotScale (x b : lsrV n) (s : ℝ) : lsrDot (lsrScale s x) b = s * lsrDot x b := by
  simp only [lsrDot,lsrScale,mul_assoc,mul_sum]

theorem fPos {Y : lsrX n m} {A : lsrA m} {g : lsrV m} (f : lsrFace Y A g) :
    0 < lsrGauge A g := by
  let u := lsrMix Y A g
  obtain ⟨i,hi⟩ := f.ne
  have p : lsrLoss u ≠ 0 := by
    intro z
    have e : lsrDot (Y i) u = 1 := f.gram i hi
    simp [lossEq z,lsrDot] at e
  have l : 0 < lsrLoss u := lt_of_le_of_ne (lossNN u) (Ne.symm p)
  have e : lsrLoss u = ∑ i ∈ A, g i := by
    rw [lsrLoss, dotMix]
    exact sum_congr rfl fun i hi => by rw [f.gram i hi, mul_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (e ▸ l))

theorem flipMix (X : lsrX n m) (s : lsrV m) (A : lsrA m) (g : lsrV m) :
    lsrMix (lsrFlip X s) A g = lsrMix X A (fun j => g j * s j) := by
  funext i
  simp only [lsrMix,lsrFlip,lsrScale,mul_assoc]

theorem incFace {s r g h : lsrV m} {A B : lsrA m} {i : Fin m}
    (small : lsrFace (lsrFlip X s) A g) (big : lsrFace (lsrFlip X r) B h)
    (ie : i ∉ A) (add : B = insert i A) (eq : ∀ j ∈ A, s j = r j)
    (full : lsrFull X) (rn : r i ≠ 0) (hn : h i ≠ 0) :
    0 < h i * (1 - lsrDot (lsrFlip X r i) (lsrMix (lsrFlip X s) A g)) := by
  subst B
  let u := lsrMix (lsrFlip X s) A g
  let v := lsrMix (lsrFlip X r) (insert i A) h
  have nz : v - u ≠ 0 := by
    intro e
    let a : lsrV m := fun j => if j = i then 0 else g j * s j
    have aux : lsrMix X (insert i A) a = u := by
      unfold u
      rw [flipMix]
      funext k
      simp only [lsrMix, sum_insert ie,show a i = 0 by simp [a], zero_mul,zero_add]
      exact sum_congr rfl fun j hj => by
        have hji : j ≠ i := fun e => ie (e ▸ hj)
        simp [a,hji]
    have ev := (sub_eq_zero.mp e).trans aux.symm
    unfold v at ev
    rw [flipMix] at ev
    have z := full _ _ _ ev i (mem_insert_self _ _)
    exact mul_ne_zero hn rn (z.trans (by simp [a]))
  have plus : 0 < lsrLoss (v-u) := lt_of_le_of_ne (lossNN _) (fun e => nz (lossEq e.symm))
  have same (j) (hj : j ∈ A) : lsrFlip X s j = lsrFlip X r j := by
    simp only [lsrFlip, eq j hj]
  have ort (j) (hj : j ∈ A) : lsrDot (lsrFlip X s j) (v-u) = 0 := by
    rw [dotSub, small.gram j hj, same j hj, big.gram j (mem_insert_of_mem hj),sub_self]
  have zu : lsrDot u (v-u) = 0 := by
    rw [dotMix]
    exact sum_eq_zero fun j hj => by rw [ort j hj,mul_zero]
  have zv : lsrDot v (v-u) = h i * (1 - lsrDot (lsrFlip X r i) u) := by
    rw [dotMix,sum_insert ie,dotSub,big.gram i (mem_insert_self _ _)]
    apply add_eq_left.mpr
    exact sum_eq_zero fun j hj => by rw [← same j hj,ort j hj,mul_zero]
  rw [lsrLoss,dotSym,dotSub,dotSym _ v,dotSym _ u,zu,zv,sub_zero] at plus
  exact plus

-- LARS formulas (2.8) through (2.16), including both signs of each candidate hit.
theorem signFacts {x C : ℝ} (p : 0 < C) (e : |x| = C) :
    |lsrSign x| = 1 ∧ lsrSign x * x = C ∧ x = lsrSign x * C := by
  rcases (abs_eq p.le).mp e with rfl|rfl
  · simp [lsrSign,not_lt.mpr p.le,p]
  · simp [lsrSign,p]

theorem signOf {s C : ℝ} (p : 0 < C) (e : |s| = 1) :
    lsrSign (s*C) = s := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with rfl|rfl
  · simp [lsrSign,not_lt.mpr p.le,p]
  · simp [lsrSign,p]

theorem signAt {x s C : ℝ} (p : 0 < C) (a : |s| = 1) (e : s*x=C) :
    |x| = C ∧ lsrSign x = s := by
  obtain rfl|rfl := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp a
  · rw [one_mul] at e
    simp [e,lsrSign,p,not_lt.mpr p.le,p.le]
  · rw [neg_one_mul] at e
    have u : x = -C := by linarith
    simp [u,lsrSign,p,p.le]

noncomputable def normal (X : lsrX n m) (c : lsrV m) (A : lsrA m) (g : lsrV m) :=
  lsrMix (lsrFlip X (lsrSigns c)) A g

theorem dirEq (X : lsrX n m) (c : lsrV m) (A : lsrA m) (g : lsrV m) :
    lsrStepDir X c A g = lsrScale (lsrGauge A g) (normal X c A g) := by
  funext k
  simp only [lsrStepDir,lsrDir,normal,lsrMix,lsrW,lsrScale,mul_sum,mul_assoc]

theorem dDot (X : lsrX n m) (c : lsrV m) (A : lsrA m) (g : lsrV m) (i : Fin m) :
    lsrDot (X i) (lsrStepDir X c A g) =
      lsrGauge A g * lsrDot (X i) (normal X c A g) := by
  rw [dirEq,dotSym,dotScale,dotSym]

theorem stepFit (X : lsrX n m) (c b : lsrV m) (A : lsrA m) (g : lsrV m) (t : ℝ) :
    lsrFit X (lsrRay b t (lsrD (lsrSigns c) A g)) =
    lsrFit X b + lsrScale t (lsrStepDir X c A g) := by
  funext i
  simp only [lsrFit,lsrRay,lsrMix,lsrD,Pi.add_apply,lsrScale,add_mul,sum_add_distrib]
  congr 1
  rw [← sum_subset (subset_univ A)]
  · simp only [lsrStepDir,lsrDir,lsrMix,lsrFlip,lsrScale,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_left hj]
    ring
  · intro j _ hj
    simp only [ite_eq_right hj,mul_zero,zero_mul]

theorem corrMove {b b' c g : lsrV m} {A : lsrA m} {t : ℝ}
    (e : b' = lsrRay b t (lsrD (lsrSigns c) A g))
    (ec : c = lsrCorr X (y-lsrFit X b)) (i : Fin m) :
    lsrCorr X (y-lsrFit X b') i = c i - t * lsrDot (X i) (lsrStepDir X c A g) := by
  rw [e,stepFit,← sub_sub]
  change lsrDot (X i) _ = _
  rw [dotSub,dotSym (X i) (lsrScale _ _),dotScale,dotSym _ (X i)]
  exact congrArg (· - t * lsrDot (X i) (lsrStepDir X c A g)) (congrFun ec.symm i)

structure FaceData (X : lsrX n m) (c : lsrV m) (C : ℝ) (A : lsrA m) (g : lsrV m) : Prop where
  pos : 0 < C
  sup : lsrSup c C
  tie : ∀ i ∈ A, |c i| = C
  face : lsrFace (lsrFlip X (lsrSigns c)) A g

structure Good (X : lsrX n m) (c b : lsrV m) (C : ℝ) (A : lsrA m) (g : lsrV m) : Prop where
  mem : ∀ i, b i ≠ 0 → i ∈ A
  align : ∀ i ∈ A, 0 ≤ lsrSigns c i * b i
  plus : ∀ i ∈ A, b i = 0 → 0 ≤ g i
  out : ∀ i ∉ A, |c i| = C → 1 < lsrDot (lsrFlip X (lsrSigns c) i) (normal X c A g)

variable {c b g : lsrV m} {C t : ℝ} {A : lsrA m}

theorem hitBound {γ u : ℝ} (next : lsrNext X c A C g γ) {i : Fin m}
    (hit : lsrHit X c A C g i u) : γ ≤ u := by
  rcases next with ⟨_,e⟩|⟨e,_⟩
  · exact e _ _ hit
  · exact False.elim (e _ _ hit)

theorem outSlope (f : FaceData X c C A g) (good : Good X c b C A g)
    {i : Fin m} (hi : i ∉ A) {s : ℝ} (hs : |s| = 1) (e : s*c i = C) :
    lsrGauge A g < s * lsrDot (X i) (lsrStepDir X c A g) := by
  obtain ⟨he,he'⟩ := signAt f.pos hs e
  have h := good.out i hi he
  rw [lsrFlip,dotScale,lsrSigns,he'] at h
  rw [dDot,mul_left_comm]
  exact lt_mul_of_one_lt_right (fPos f.face) h

theorem outBound (f : FaceData X c C A g) (good : Good X c b C A g)
    {γ : ℝ} (next : lsrNext X c A C g γ) (p : 0 ≤ t) (u : t ≤ γ)
    {i : Fin m} (hi : i ∉ A) {s : ℝ} (hs : |s| = 1) :
    s*(c i - t*lsrDot (X i) (lsrStepDir X c A g)) ≤ C-t*lsrGauge A g := by
  let d := lsrGauge A g - s * lsrDot (X i) (lsrStepDir X c A g)
  have a : s*c i ≤ C := (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact f.sup.1 i)
  have aux : t*d ≤ C - s*c i := by
    by_cases pos : 0 < d
    · have nn : 0 < C-s*c i := sub_pos.mpr (lt_of_le_of_ne a fun e =>
        (not_lt.mpr pos.le) (sub_neg.mpr (outSlope f good hi hs e)))
      have hh : lsrHit X c A C g i ((C-s*c i)/d) :=
        ⟨hi,div_pos nn pos,s,hs,pos.ne',rfl⟩
      exact (le_div_iff₀ pos).mp (u.trans (hitBound next hh))
    · exact (mul_nonpos_of_nonneg_of_nonpos p (le_of_not_gt pos)).trans (sub_nonneg.mpr a)
  unfold d at aux
  linarith only [aux]

-- Keep the dual bound on the closed segment, including its endpoint.
noncomputable def lineC (X : lsrX n m) (c : lsrV m) (A : lsrA m)
    (g : lsrV m) (t : ℝ) : lsrV m :=
  fun i => c i - t*lsrDot (X i) (lsrStepDir X c A g)

theorem boundC (f : FaceData X c C A g) (good : Good X c b C A g)
    {γ : ℝ} (next : lsrNext X c A C g γ) (p : 0 ≤ t) (u : t ≤ γ) :
    0 ≤ C - t*lsrGauge A g ∧ lsrSup (lineC X c A g t) (C-t*lsrGauge A g) ∧
    ∀ i ∈ A, lineC X c A g t i = lsrSigns c i * (C-t*lsrGauge A g) := by
  have outside (i) (hi : i ∉ A) : |lineC X c A g t i| ≤ C-t*lsrGauge A g := by
    apply abs_le.mpr
    constructor
    · have e := outBound f good next p u hi (s := -1) (by norm_num)
      rw [neg_one_mul] at e
      exact neg_le.mp e
    · have e := outBound f good next p u hi (s := 1) (by norm_num)
      rw [one_mul] at e
      exact e
  have nn : 0 ≤ C-t*lsrGauge A g := by
    rcases next with ⟨⟨i,hi,_⟩,_⟩|⟨_,rfl⟩
    · exact (abs_nonneg _).trans (outside i hi)
    · exact sub_nonneg.mpr ((le_div_iff₀ (fPos f.face)).mp u)
  have inside (i) (hi : i ∈ A) :
      lineC X c A g t i = lsrSigns c i * (C-t*lsrGauge A g) := by
    have h : lsrSigns c i * lsrDot (X i) (normal X c A g) = 1 := by
      rw [← dotScale]
      exact f.face.gram i hi
    obtain ⟨hs,_,hc⟩ := signFacts f.pos (f.tie i hi)
    have e : lsrDot (X i) (normal X c A g) = lsrSigns c i := by
      change |lsrSigns c i| = _ at hs
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with he|he <;>
        rw [he] at h ⊢ <;> linarith
    rw [lineC,dDot,e]
    simp only [lsrSigns]
    linarith only [hc]
  have eq (i) (hi : i ∈ A) : |lineC X c A g t i| = C-t*lsrGauge A g := by
    rw [inside i hi,abs_mul,abs_of_nonneg nn,lsrSigns,(signFacts f.pos (f.tie i hi)).1,one_mul]
  obtain ⟨j,hj⟩ := f.face.ne
  exact ⟨nn,⟨fun i => if h : i ∈ A then (eq i h).le else outside i h, j,eq j hj⟩,inside⟩

-- Control the first positive zero in (3.4) and (3.5).
theorem dSign (f : FaceData X c C A g) (i : Fin m) (hi : i ∈ A) :
    lsrSigns c i * lsrD (lsrSigns c) A g i = lsrGauge A g * g i := by
  rw [lsrD,ite_eq_left hi,lsrW,lsrScale,← mul_assoc]
  have e : |lsrSigns c i| = 1 := (signFacts f.pos (f.tie i hi)).1
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e with he|he <;> rw [he] <;> ring

theorem noFlip (f : FaceData X c C A g) (good : Good X c b C A g)
    (p : 0 ≤ t) (before : ∀ i u, lsrCross b (lsrD (lsrSigns c) A g) i u → t ≤ u)
    (i : Fin m) (hi : i ∈ A) :
    0 ≤ lsrSigns c i * lsrRay b t (lsrD (lsrSigns c) A g) i := by
  let s := lsrSigns c i
  let d := lsrD (lsrSigns c) A g
  have a : 0 ≤ s * b i := good.align i hi
  change 0 ≤ s * (b i + t * d i)
  rw [mul_add,mul_left_comm s t]
  by_cases pos : 0 ≤ s * d i
  · exact add_nonneg a (mul_nonneg p pos)
  have neg : s * d i < 0 := lt_of_not_ge pos
  have dn : d i ≠ 0 := right_ne_zero_of_mul neg.ne
  have sn : s ≠ 0 := left_ne_zero_of_mul neg.ne
  have bp : 0 < s * b i := by
    apply lt_of_le_of_ne a
    intro e
    have bz := (mul_eq_zero.mp e.symm).resolve_left sn
    apply pos
    unfold s d
    rw [dSign f i hi]
    exact mul_nonneg (fPos f.face).le (good.plus i hi bz)
  have eq : -(s*b i)/(s*d i) = lsrBreak b d i := by
    rw [lsrBreak,← mul_neg, mul_div_mul_left _ _ sn]
  have pc : 0 < lsrBreak b d i := eq ▸ div_pos_of_neg_of_neg (neg_neg_of_pos bp) neg
  have tt := before i _ ⟨dn,rfl,pc⟩
  rw [← eq] at tt
  have el := (le_div_iff_of_neg neg).mp tt
  linarith only [el]

theorem atCross (f : FaceData X c C A g) (good : Good X c b C A g)
    {i : Fin m} (hit : lsrCross b (lsrD (lsrSigns c) A g) i t) :
    i ∈ A ∧ lsrRay b t (lsrD (lsrSigns c) A g) i = 0 ∧ g i < 0 := by
  let d := lsrD (lsrSigns c) A g
  obtain ⟨hn,et,p⟩ := hit
  have hi : i ∈ A := by
    by_contra e
    exact hn (by simp [lsrD,e])
  have eq : t*d i = -b i := by
    rw [et,lsrBreak]
    exact div_mul_cancel₀ _ hn
  have nz : b i ≠ 0 := by
    intro h
    exact (mul_ne_zero p.ne' hn) (eq.trans (by simp [h]))
  have a : 0 < lsrSigns c i * b i := by
    have es : |lsrSigns c i| = 1 := (signFacts f.pos (f.tie i hi)).1
    exact lt_of_le_of_ne (good.align i hi) (Ne.symm (mul_ne_zero (abs_pos.mp (by rw [es];norm_num)) nz))
  refine ⟨hi,?_,?_⟩
  · change b i + t*d i = 0
    rw [eq,add_neg_cancel]
  · by_contra! e
    have v : 0 ≤ t*(lsrSigns c i*d i) := mul_nonneg p.le
      (by unfold d; rw [dSign f i hi]; exact mul_nonneg (fPos f.face).le e)
    rw [mul_left_comm,eq,mul_neg] at v
    exact (not_lt.mpr v) (neg_neg_of_pos a)

-- Complementarity on each segment and the initial knot.
theorem idle (good : Good X c b C A g) {i : Fin m} (hi : i ∉ A) :
    lsrRay b t (lsrD (lsrSigns c) A g) i = 0 := by
  have bz : b i = 0 := Classical.byContradiction fun h => hi (good.mem i h)
  simp [lsrRay,lsrD,lsrScale,bz,hi]

theorem segment (f : FaceData X c C A g) (good : Good X c b C A g)
    (ec : c = lsrCorr X (y-lsrFit X b))
    {γ : ℝ} (next : lsrNext X c A C g γ) (p : 0 ≤ t) (u : t ≤ γ)
    (before : ∀ i v, lsrCross b (lsrD (lsrSigns c) A g) i v → t ≤ v) :
    KKT X y (lsrRay b t (lsrD (lsrSigns c) A g)) (C-t*lsrGauge A g) := by
  have mov := corrMove (A:=A) (g:=g) (t:=t) rfl ec
  obtain ⟨nn,sup,inside⟩ := boundC f good next p u
  refine ⟨nn, fun j => ?_,fun j => ?_⟩
  · rw [mov]
    exact sup.1 j
  · rw [mov]
    by_cases hj : j ∈ A
    · change _ * lineC X c A g t j = _
      have e := noFlip f good p before j hj
      rw [inside j hj,← mul_assoc,mul_comm _ (lsrSigns c j),← abs_of_nonneg e,abs_mul]
      have sj : |lsrSigns c j| = 1 := (signFacts f.pos (f.tie j hj)).1
      rw [sj,one_mul]
    · rw [idle good hj, zero_mul, abs_zero, zero_mul]

theorem supUnique {a : lsrV m} {u v : ℝ} (p : lsrSup a u) (q : lsrSup a v) : u = v := by
  obtain ⟨i,hi⟩ := p.2
  obtain ⟨j,hj⟩ := q.2
  exact le_antisymm (hi ▸ q.1 i) (hj ▸ p.1 j)

theorem uniqZero {c b : lsrV m} {C : ℝ}
    (one : (lsrActive c C \ lsrSupport b).card = 1)
    {i j : Fin m} (i1 : |c i| = C) (i0 : b i = 0) (j1 : |c j| = C) (j0 : b j = 0) :
    i = j := by
  obtain ⟨a,h⟩ := card_eq_one.mp one
  have e (k : Fin m) (hk : |c k| = C) (bk : b k = 0) : k = a := by
    have hk' : k ∈ lsrActive c C \ lsrSupport b := by
      simp [lsrActive,lsrSupport,hk,bk]
    rwa [h,mem_singleton] at hk'
  exact (e i i1 i0).trans (e j j1 j0).symm

theorem initGood (f : FaceData X c C A g) (e : A = lsrActive c C)
    (one : (lsrActive c C \ lsrSupport (0:lsrV m)).card = 1) :
    Good X c 0 C A g := by
  refine ⟨fun _ h => (h rfl).elim, fun i _ => by simp, ?_, ?_⟩
  · intro i hi _
    have d : ∀ j ∈ A, j = i := fun j hj => uniqZero one (f.tie j hj) rfl (f.tie i hi) rfl
    have a : A = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,d⟩
    have s : 0 ≤ ∑ i ∈ A, g i := by
      have h : lsrLoss (lsrMix (lsrFlip X (lsrSigns c)) A g) = ∑ i ∈ A, g i := by
        rw [lsrLoss,dotMix]
        exact sum_congr rfl fun i hi => by rw [f.face.gram i hi,mul_one]
      exact h ▸ lossNN _
    rwa [a,sum_singleton] at s
  · exact fun i hi he => (hi (by simp [e,lsrActive,he])).elim

-- At a knot handle separately a single entry and the strict truncation (3.6).
variable {cc bb gg : lsrV m} {D : ℝ} {B : lsrA m}

theorem enterSlope (f : FaceData X c C A g) (good : Good X c b C A g)
    {i : Fin m} (hi : i ∉ A) (p : 0 < t)
    (hc : cc = lineC X c A g t) (ed : D = C - t*lsrGauge A g)
    (pd : 0 < D) (tie : |cc i| = D) :
    lsrDot (lsrFlip X (lsrSigns cc) i) (normal X c A g) < 1 := by
  let s := lsrSigns cc i
  let r := lsrDot (X i) (lsrStepDir X c A g)
  have hs : |s| = 1 := (signFacts pd tie).1
  have h : s * cc i = D := (signFacts pd tie).2.1
  have h' : s * (c i - t*r) = C-t*lsrGauge A g :=
    (congrArg (s * ·) (congrFun hc i).symm).trans (h.trans ed)
  have a : s*c i ≤ C := (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact f.sup.1 i)
  have lt : s*c i < C := by
    apply lt_of_le_of_ne a
    intro e
    have more : lsrGauge A g < s*r := outSlope f good hi hs e
    linarith only [mul_lt_mul_of_pos_left more p,e,h']
  have lt' : s*r < lsrGauge A g := by
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [h',lt]
  unfold r at lt'
  rw [dDot,mul_left_comm] at lt'
  rw [lsrFlip,dotScale]
  exact (mul_lt_mul_iff_right₀ (fPos f.face)).mp (lt'.trans_eq (mul_one _).symm)

theorem carry (f : FaceData X c C A g) (good : Good X c b C A g)
    (full : lsrFull X) (p : 0 < t)
    (before : ∀ j v, lsrCross b (lsrD (lsrSigns c) A g) j v → t ≤ v)
    (hc : cc = lineC X c A g t) (ed : D = C - t*lsrGauge A g)
    (eb : bb = lsrRay b t (lsrD (lsrSigns c) A g))
    (nf : FaceData X cc D B gg)
    (one : (lsrActive cc D \ lsrSupport bb).card = 1)
    (inside : ∀ i ∈ A, cc i = lsrSigns c i * D)
    (event : B = lsrActive cc D ∧ A ≠ B ∨
      ∃ j, lsrCross b (lsrD (lsrSigns c) A g) j t ∧ B = A.erase j) :
    Good X cc bb D B gg := by
  have tie (i) (hi : i ∈ A) : |cc i| = D := by
    rw [inside i hi,abs_mul,lsrSigns,(signFacts f.pos (f.tie i hi)).1,one_mul,abs_of_pos nf.pos]
  have eq (i) (hi : i ∈ A) : lsrSigns c i = lsrSigns cc i := by
    change _ = lsrSign (cc i)
    rw [inside i hi,signOf nf.pos (show |lsrSigns c i| = 1 from (signFacts f.pos (f.tie i hi)).1)]
  have active (i) (hi : i ∉ A) : bb i = 0 := by rw [eb]; exact idle good hi
  have old (i) (hi : bb i ≠ 0) : i ∈ A := Classical.byContradiction fun e => hi (active i e)
  have align (i) (_ : i ∈ B) : 0 ≤ lsrSigns cc i * bb i := by
    by_cases hi : i ∈ A
    · rw [← eq i hi,eb]
      exact noFlip f good p.le before i hi
    · rw [active i hi,mul_zero]
  rcases event with ⟨act,changeSet⟩|⟨j,cross,drop⟩
  · have incl : A ⊆ B := fun i hi => by simp [act,lsrActive,tie i hi]
    have outside (i) (hi : i ∉ B) (e : |cc i| = D) : 1 < lsrDot
        (lsrFlip X (lsrSigns cc) i) (normal X cc B gg) :=
      False.elim (hi (by simp [act,lsrActive,e]))
    refine ⟨fun i h => incl (old i h),align,?_,outside⟩
    intro i hi hz
    have ex : ∃ j ∈ B, j ∉ A := by
      by_contra! h
      exact changeSet (Subset.antisymm incl (fun j hj => h j hj))
    obtain ⟨j,hj,hj'⟩ := ex
    have same : ∀ k ∈ B, k ∉ A → k = i := fun k hk h =>
      uniqZero one (nf.tie k hk) (active k h) (nf.tie i hi) hz
    have ie : i ∉ A := (same j hj hj') ▸ hj'
    have add : B = insert i A := by
      apply Subset.antisymm
      · intro k hk
        exact mem_insert.mpr (or_iff_not_imp_right.mpr (same k hk))
      · exact insert_subset hi incl
    by_contra! neg
    have rn : lsrSigns cc i ≠ 0 := abs_pos.mp
      ((show (0:ℝ) < 1 by norm_num).trans_eq (signFacts nf.pos (nf.tie i hi)).1.symm)
    have h := incFace f.face nf.face ie add eq full rn neg.ne
    have sp := enterSlope f good ie p hc ed nf.pos (nf.tie i hi)
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr sp.le))) h
  · obtain ⟨hj,vj,gn⟩ := atCross f good cross
    have jz : bb j = 0 := by rw [eb]; exact vj
    have sub : B ⊆ A := by rw [drop]; exact erase_subset _ _
    have x : j ∉ B := by simp [drop]
    refine ⟨?_,align,?_,?_⟩
    · intro i hi
      rw [drop]
      exact mem_erase.mpr ⟨fun e => hi (e.symm ▸ jz),old i hi⟩
    · intro i hi hz
      have e := uniqZero one (nf.tie i hi) hz (tie j hj) jz
      exact (x (e ▸ hi)).elim
    · intro i hi ht
      have bz : bb i = 0 := by
        by_contra nz
        have hx := old i nz
        by_cases h : i = j
        · exact nz (h.symm ▸ jz)
        · exact hi (by rw [drop]; exact mem_erase.mpr ⟨h,hx⟩)
      have e := uniqZero one ht bz (tie j hj) jz
      subst i
      have rn : lsrSigns c j ≠ 0 := abs_pos.mp
        ((show (0:ℝ) < 1 by norm_num).trans_eq (signFacts f.pos (f.tie j hj)).1.symm)
      have add : A = insert j B := by rw [drop,insert_erase hj]
      have h := incFace nf.face f.face x add (fun k hk => (eq k (sub hk)).symm) full rn gn.ne
      rw [lsrFlip,← eq j hj]
      change 1 < lsrDot (lsrFlip X (lsrSigns c) j) (lsrMix (lsrFlip X (lsrSigns cc)) B gg)
      by_contra! ng
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg gn.le (sub_nonneg.mpr ng))) h

-- Induct over the given finite track and cover all nonnegative budgets.
variable {k : ℕ}

theorem readNode (run : lsrRun lsrMode.lasso X y P) (hk : k < P.L) :
    FaceData X (lsrCC X y P k) (P.C k) (P.A k) (P.g k) ∧ P.B k = P.A k := by
  obtain ⟨p,s,sub,f,h⟩ := (run.1.2.2 k hk).1
  have e : P.B k = P.A k := by simpa using h
  rw [e] at f
  exact ⟨⟨p,s,fun i hi => (mem_filter.mp (sub hi)).2,f⟩,e⟩

theorem readStep (run : lsrRun lsrMode.lasso X y P) (hk : k < P.L) :
    0 < P.t k ∧
    P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrD (lsrSigns (lsrCC X y P k)) (P.A k) (P.g k)) ∧
    (∃ γ, lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) γ ∧ P.t k ≤ γ) ∧
    (∀ i v, lsrCross (P.b k) (lsrD (lsrSigns (lsrCC X y P k)) (P.A k) (P.g k)) i v → P.t k ≤ v) ∧
    ((∃ M, lsrSup (lsrCC X y P (k+1)) M ∧ P.A (k+1) = lsrActive (lsrCC X y P (k+1)) M) ∨
      ∃ i, lsrCross (P.b k) (lsrD (lsrSigns (lsrCC X y P k)) (P.A k) (P.g k)) i (P.t k) ∧
        P.A (k+1) = (P.A k).erase i) := by
  have tr := (run.1.2.2 k hk).2
  simp only [lsrTransition,lsrDrift,(readNode run hk).2] at tr
  obtain ⟨p,e,γ,nx,ev⟩ := tr
  rcases ev with ⟨e',non,add⟩|⟨_,lt,i,first,drop⟩
  · exact ⟨p,e,⟨γ,nx,e'.le⟩,fun j v h => e'.trans_le (non trivial j v h),Or.inl add⟩
  · exact ⟨p,e,⟨γ,nx,lt.le⟩,first.2,Or.inr ⟨i,first.1,drop⟩⟩

theorem goodAt (run : lsrRun lsrMode.lasso X y P) (single : rqSingle X y P)
    (full : lsrFull X) (hk : k < P.L) :
    Good X (lsrCC X y P k) (P.b k) (P.C k) (P.A k) (P.g k) := by
  induction k with
  | zero =>
    have f := (readNode run hk).1
    obtain ⟨M,s,e⟩ := run.1.2.1
    have one := single.1 0 hk
    rw [run.1.1] at one ⊢
    rw [supUnique s f.sup] at e
    exact initGood f e one
  | succ k ih =>
    have h : k < P.L := by omega
    have good := ih h
    have f := (readNode run h).1
    have nf := (readNode run hk).1
    obtain ⟨p,step,⟨γ,nx,u⟩,before,ev⟩ := readStep run h
    have hc : lsrCC X y P (k+1) = lineC X (lsrCC X y P k) (P.A k) (P.g k) (P.t k) :=
      funext fun j => corrMove (X:=X) (y:=y) step rfl j
    obtain ⟨_,ns,inside⟩ := boundC f good nx p.le u
    rw [← hc] at ns inside
    have ed := supUnique nf.sup ns
    rw [← ed] at inside
    apply carry f good full p before hc ed step nf (single.1 _ hk) inside
    rcases ev with ⟨M,sm,act⟩|drop
    · rw [supUnique sm nf.sup] at act
      refine Or.inl ⟨act,?_⟩
      intro e
      have ch := (single.2.2 k hk).2
      simp [e] at ch
    · exact Or.inr drop

theorem alongKKT (run : lsrRun lsrMode.lasso X y P) (single : rqSingle X y P)
    (full : lsrFull X) {a : lsrV m} (ha : lsrAlong X y P a) : ∃ C, KKT X y a C := by
  rcases ha with rfl|⟨k,hk,t,ht,rfl⟩
  · exact ⟨0,le_rfl,fun j => by rw [run.2 j,abs_zero],fun j => by rw [run.2 j,mul_zero,mul_zero]⟩
  obtain ⟨f,e⟩ := readNode run hk
  obtain ⟨_,_,⟨γ,nx,u⟩,before,_⟩ := readStep run hk
  rw [lsrDrift,e]
  exact ⟨_,segment f (goodAt run single full hk) rfl nx ht.1 (ht.2.trans u)
    (fun j v h => ht.2.trans (before j v h))⟩

theorem solution : Audit.A4061.claim_1 := by
  intro n m X y P des _ run single
  have full := des.2.2
  constructor
  · intro t ht b hb
    by_cases e : t ≤ lsrL (P.b P.L)
    · obtain ⟨a,ha,ea⟩ := cover le_rfl run t ht e
      obtain ⟨C,h⟩ := alongKKT run single full ha
      rw [(optimal h ea.le (congrArg (· * C) ea.symm) full).2 b hb]
      exact ha
    · have z : KKT X y (P.b P.L) 0 :=
        ⟨le_rfl,fun j => by rw [run.2 j,abs_zero],fun j => by rw [run.2 j,mul_zero,mul_zero]⟩
      exact Or.inl ((optimal z (le_of_not_ge e) (by simp) full).2 b hb)
  · intro a ha
    obtain ⟨C,h⟩ := alongKKT run single full ha
    exact (optimal h le_rfl rfl full).1

end Sub.S9942
