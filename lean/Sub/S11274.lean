import Audit.A4038
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11274

open Audit.A4038 Set Filter Topology
open scoped Classical
variable {n m : ℕ} {X : lsrX n m} {y : lsrV n} {b v : lsrV m}
  {Z : ℝ} {w : ℝ → lsrV m} {P : lsrTrack n m}

noncomputable def stD (X : lsrX n m) (p q : lsrV m) :=
  lsrLoss (lsrFit X p - lsrFit X q)

lemma stSymm (X : lsrX n m) (p q : lsrV m) : stD X p q = stD X q p := by
  unfold stD
  rw [lsrLossEq,lsrLossEq,lsrDotComm]
  ring

lemma stDeriv {z : ℝ} {I : Set ℝ} (hw : HasDerivWithinAt w v I z) (X : lsrX n m)
    (p : lsrV m) :
    HasDerivWithinAt (fun t => stD X (w t) p)
      (2*lsrDot (lsrFit X v) (lsrFit X (w z)-lsrFit X p)) I z := by
  have hh (i : Fin n) :
      HasDerivWithinAt (fun t => lsrFit X (w t) i) (lsrFit X v i) I z := by
    simpa only [lsrFit,lsrMix] using
      (HasDerivWithinAt.fun_sum (u:=Finset.univ)
        (fun j _ => ((hasDerivWithinAt_pi.mp hw) j).mul_const (X j i)))
  have hg (i : Fin n) := (hh i).sub_const (lsrFit X p i)
  have ht := HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun i _ => (hg i).mul (hg i))
  convert! ht using 1
  simp only [lsrDot,Pi.sub_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma stSub {R S u : lsrV n} {C D : ℝ} {A : lsrA m}
    (h : lsrInitial (lsrCorr X R) C A) (hs : lsrSup (lsrCorr X S) D)
    (hu : lsrSimplex (lsrFlip X (lsrSigns (lsrCorr X R))) A u) :
    C-D ≤ lsrDot u (R-S) := by
  obtain ⟨p,hp,h1,rfl⟩ := hu
  rw [lsrDotMix]
  conv_lhs => rw [← one_mul (C-D),← h1,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi))
  have he : |lsrCorr X R i| = C := by
    rw [h.2.2] at hi
    exact (Finset.mem_filter.mp hi).2
  rw [lsrFlip,lsrDotScale,lsrDotSub,mul_sub]
  change C-D ≤ lsrSign (lsrCorr X R i)*lsrCorr X R i -
    lsrSign (lsrCorr X R i)*lsrCorr X S i
  rw [rrSignDot,he]
  apply sub_le_sub_left
  have hd := hs.1 i
  unfold lsrSign
  split_ifs <;> nlinarith [le_abs_self (lsrCorr X S i),neg_le_abs (lsrCorr X S i)]

lemma stLim {f : ℝ → ℝ} {z D : ℝ} (hf : HasDerivWithinAt f D (Ici z) z) :
    Tendsto (slope f z) (𝓝[>] z) (𝓝 D) := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf
  apply hf.mono_left (nhdsWithin_mono _ ?_)
  intro r hr
  change z < r at hr
  exact ⟨hr.le,hr.ne'⟩

lemma stMinimum {f : ℝ → ℝ} {z D Z : ℝ} (hf : HasDerivWithinAt f D (Ici z) z)
    (hz : z ∈ Ico (0:ℝ) Z) (h : ∀ t ∈ Icc (0:ℝ) Z, f z ≤ f t) : 0 ≤ D := by
  apply ge_of_tendsto (stLim hf)
  filter_upwards [Ioo_mem_nhdsGT hz.2] with r hr
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h r ⟨hz.1.trans hr.1.le,hr.2.le⟩)) (sub_nonneg.mpr hr.1.le)

lemma stProject {u : ℝ → lsrV m} {x z : ℝ} {C : ℝ} {A : lsrA m}
    (hw : lsrIdeal X y Z w) (hz : z ∈ Icc (0:ℝ) Z)
    (hp : ∀ t ∈ Icc (0:ℝ) Z, stD X (u x) (w z) ≤ stD X (u x) (w t))
    (hc : lsrInitial (lsrCorr X (y-lsrFit X (u x))) C A)
    {a : ℝ} (ha : 0 < a) (hu : lsrSimplex
      (lsrFlip X (lsrSigns (lsrCorr X (y-lsrFit X (u x))))) A (lsrScale a (lsrFit X v))) :
    2*lsrDot (lsrFit X v) (lsrFit X (u x)-lsrFit X (w z)) ≤ 0 := by
  have low : ∃ D, lsrSup (lsrCorr X (y-lsrFit X (w z))) D ∧ D ≤ C := by
    rcases eq_or_lt_of_le hz.2 with he|he
    · subst z
      obtain ⟨j,_⟩ := hc.2.1.2
      exact ⟨0,⟨fun i => by rw [hw.2.2.1 i,abs_zero], j,by rw [hw.2.2.1 j,abs_zero]⟩,hc.1.le⟩
    obtain ⟨D,B,r,b,hD,hr,hb,hg⟩ := hw.2.2.2.2 z ⟨hz.1,he⟩
    have hmin := stMinimum (stDeriv hr X (u x)) ⟨hz.1,he⟩ (by
      intro t ht
      rw [stSymm X (w z),stSymm X (w t)]
      exact hp t ht)
    have hq := stSub hD hc.2.1 hg.1
    rw [sub_sub_sub_cancel_left,lsrDotScale] at hq
    have hn : lsrDot (lsrFit X r) (lsrFit X (u x)-lsrFit X (w z)) =
        -lsrDot (lsrFit X r) (lsrFit X (w z)-lsrFit X (u x)) := by
      rw [lsrDotSub,lsrDotSub]; ring
    refine ⟨D,hD.2.1,?_⟩
    rw [hn] at hq
    nlinarith
  obtain ⟨D,hD,hd⟩ := low
  have hq := stSub hc hD hu
  rw [sub_sub_sub_cancel_left,lsrDotScale,lsrDotSub] at hq
  rw [lsrDotSub]
  nlinarith

lemma stCont (X : lsrX n m) : Continuous (Function.uncurry (stD X)) := by
  unfold Function.uncurry stD lsrLoss lsrDot lsrFit lsrMix
  simp only [Pi.sub_apply]
  fun_prop

lemma stSubset {Q : ℝ} {u : ℝ → lsrV m} (hx : lsrDesign X)
    (hw : lsrIdeal X y Z w) (hu : lsrIdeal X y Q u) :
    u '' Icc 0 Q ⊆ w '' Icc 0 Z := by
  let K := w '' Icc 0 Z
  have hn : (0 : lsrV m) ∈ K := ⟨0,⟨le_rfl,hw.1⟩,hw.2.1⟩
  have hc : IsCompact K := isCompact_Icc.image_of_continuousOn hw.2.2.2.1
  let D := fun r => sInf (stD X (u r) '' K)
  have hD : ContinuousOn D (Icc 0 Q) :=
    (hc.continuous_sInf (f:=stD X) (stCont X)).comp_continuousOn hu.2.2.2.1
  have hk (r : ℝ) : IsCompact (stD X (u r) '' K) :=
    hc.image ((stCont X).comp (continuous_const.prodMk continuous_id))
  have hle (r : ℝ) (p : lsrV m) (hp : p ∈ K) : D r ≤ stD X (u r) p :=
    csInf_le (hk r).bddBelow ⟨p,hp,rfl⟩
  have hmem (r : ℝ) : ∃ z ∈ Icc (0:ℝ) Z, stD X (u r) (w z) = D r := by
    obtain ⟨p,⟨z,hz,rfl⟩,he⟩ := (hk r).sInf_mem ((show K.Nonempty from ⟨_,hn⟩).image _)
    exact ⟨z,hz,he⟩
  have h0 : D 0 ≤ 0 := by
    refine (hle _ _ hn).trans_eq ?_
    rw [hu.2.1,stD,sub_self]
    simp [lsrLoss,lsrDot]
  have hb : ∀ x ∈ Icc (0:ℝ) Q, D x ≤ 0 := by
    refine fun x h => image_le_of_liminf_slope_right_le_deriv_boundary
      (B:=fun _ => 0) (B':=fun _ => 0) hD h0 continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) ?_ h
    intro r hr a ha
    obtain ⟨z,hz,he⟩ := hmem r
    obtain ⟨C,A,v,t,hc',hv,ht,hd⟩ := hu.2.2.2.2 r hr
    have hmin (s) (hs : s ∈ Icc (0:ℝ) Z) : stD X (u r) (w z) ≤ stD X (u r) (w s) :=
      he.le.trans (hle _ _ ⟨s,hs,rfl⟩)
    have hq := stProject hw hz hmin hc' ht hd.1
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,(stLim (stDeriv hv X (w z))).eventually
      (gt_mem_nhds (hq.trans_lt ha))] with l hl hl'
    apply lt_of_le_of_lt _ hl'
    rw [slope_def_field,slope_def_field]
    exact div_le_div_of_nonneg_right (sub_le_sub (hle _ _ ⟨z,hz,rfl⟩) he.le)
      (sub_nonneg.mpr (show r < l from hl).le)
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨z,hz,he⟩ := hmem r
  have hfit := sub_eq_zero.mp (lsrLossZero _ (le_antisymm (he.le.trans (hb r hr)) (lsrZero _)))
  exact ⟨z,hz,funext fun i => hx.2.2 Finset.univ _ _ hfit.symm i (Finset.mem_univ i)⟩

open Finset
lemma stTangent {X : lsrX n m} {A : lsrA m} {p : lsrV m} {u : lsrV n}
    (hx : ∀ j ∈ A, lsrLoss (X j) = 1) (hp : ∀ i ∈ A, 0 ≤ p i) (hm : lsrConeMin X A u (lsrMix X A p))
    {j : Fin m} (hj : j ∈ A) :
    lsrDot (X j) (u-lsrMix X A p) ≤ 0 ∧
    (0 < p j → lsrDot (X j) (u-lsrMix X A p) = 0) := by
  let d := lsrDot (X j) (u-lsrMix X A p)
  have hh (t : ℝ) (h : 0 ≤ p j+t) : 0 ≤ -2*d*t + t^2 := by
    have hz := hm.2 _ (lsrLiftCone hp hj h)
    unfold lsrRay at hz
    rw [← sub_sub] at hz
    have hd := lsrDiff (u-lsrMix X A p) (X j) t
    rw [hx j hj,one_mul] at hd
    exact hd ▸ sub_nonneg.mpr hz
  have hn : d ≤ 0 := by
    by_contra! h
    nlinarith [hh d (add_nonneg (hp j hj) h.le)]
  refine ⟨hn,fun h => le_antisymm hn ?_⟩
  change 0 ≤ d
  by_contra! hd
  let a := min (p j) (-d)
  have h1 : 0 < a := lt_min h (neg_pos.mpr hd)
  have h2 : a ≤ -d := min_le_right _ _
  have h3 : a ≤ p j := min_le_left _ _
  nlinarith [hh (-a) (by linarith),mul_le_mul_of_nonneg_left h2 h1.le]
lemma stHat {X : lsrX n m} {A B : lsrA m} {p g q : lsrV m}
    (hx : ∀ j ∈ A, lsrLoss (X j) = 1) (ha : lsrFace X A g) (hb : lsrFace X B q) (hh : lsrHat X A B g p) :
    B ⊆ A ∧ lsrCone X B (lsrMix X A p) ∧
    lsrMix X A p = lsrScale (lsrGauge A g / lsrGauge B q) (lsrDir X B q) := by
  have sub : B ⊆ A := by rw [hh.2.1];exact filter_subset _ _
  have hc : lsrCone X B (lsrMix X A p) := by
    refine ⟨p,fun i hi => hh.1 i (sub hi),?_⟩
    funext i
    symm
    apply sum_subset sub
    intro j hj hn
    have he : ¬0 < p j := fun e => hn (by rw [hh.2.1];exact mem_filter.mpr ⟨hj,e⟩)
    rw [le_antisymm (not_lt.mp he) (hh.1 j hj),zero_mul]
  have sp : lsrSpans X B (lsrMix X A p) := ⟨hc.choose,hc.choose_spec.2⟩
  have ort : lsrProj X B (lsrDir X A g) (lsrMix X A p) := by
    refine ⟨sp,?_⟩
    intro j hj
    rw [hh.2.1] at hj
    exact (stTangent hx hh.1 hh.2.2 (mem_filter.mp hj).1).2 (mem_filter.mp hj).2
  have hw := (lsrDown ha hb sub).1
  refine ⟨sub,hc,lsrSpanUnique sp hw.1 ?_⟩
  intro j hj
  have h1 := ort.2 j hj
  have h2 := hw.2 j hj
  rw [lsrDotSub] at h1 h2
  exact (sub_eq_zero.mp h1).symm.trans (sub_eq_zero.mp h2)

lemma stDir {A B : lsrA m} {p g q : lsrV m}
    (hx : ∀ j ∈ A, lsrLoss (X j) = 1) (ha : lsrFace X A g)
    (hb : lsrFace X B q) (hh : lsrHat X A B g p) :
    B ⊆ A ∧ lsrSimplex X B (lsrNear X B q) ∧
    ∀ j ∈ A, lsrGauge B q ≤ lsrDot (X j) (lsrDir X B q) := by
  obtain ⟨sub,hc,hrep⟩ := stHat hx ha hb hh
  have hga := lsrGaugePos ha
  have hgb := lsrGaugePos hb
  have hv := lsrConeScale hc (show 0 ≤ lsrGauge B q ^ 2 / lsrGauge A g by positivity)
  rw [hrep,lsrScaleMul,show lsrGauge B q ^ 2 / lsrGauge A g * (lsrGauge A g/lsrGauge B q)
    = lsrGauge B q by field_simp] at hv
  refine ⟨sub,lsrSimple hb (fun _ h => h) hv (lsrNearAffine hb),?_⟩
  intro j hj
  have hz := (stTangent hx hh.1 hh.2.2 hj).1
  rw [lsrDotSub,hrep,lsrDotScaleR,lsrEqual ha hj] at hz
  replace hz := sub_nonpos.mp hz
  field_simp at hz
  exact hz

lemma stSign {x s C : ℝ} (hs : |s| = 1) (hC : 0 < C) (hx : s*x = C) :
    |x| = C ∧ lsrSign x = s := by
  rcases (abs_eq zero_le_one).mp hs with rfl|rfl
  · rw [one_mul] at hx
    rw [hx]
    simp [lsrSign,hC,hC.le,not_lt.mpr hC.le]
  · rw [neg_one_mul] at hx
    have h : x < 0 := by linarith
    simp [lsrSign,h,abs_of_neg h,hx]

lemma stOut {c g : lsrV m} {C T t : ℝ} {A B : lsrA m}
    (hc : lsrInitial c C A) (hn : lsrNext X c B C g T)
    (hd : ∀ j ∈ A, lsrGauge B g ≤ lsrDot (lsrFlip X (lsrSigns c) j) (lsrStepDir X c B g))
    (ht : t ∈ Ico (0:ℝ) T) {j : Fin m} (hj : j ∉ B) :
    |c j - t*lsrDot (X j) (lsrStepDir X c B g)| ≤ C - t*lsrGauge B g ∧
    (|c j - t*lsrDot (X j) (lsrStepDir X c B g)| = C - t*lsrGauge B g →
      0 < C - t*lsrGauge B g → j ∈ A ∧ lsrSign (c j - t*lsrDot (X j) (lsrStepDir X c B g)) = lsrSign (c j)) := by
  let a := lsrGauge B g
  let b := lsrDot (X j) (lsrStepDir X c B g)
  obtain ⟨s,hs,he⟩ := lsrSignedAbs (c j-t*b)
  have hle : s*c j ≤ C := (le_abs_self _).trans (by rw [abs_mul,hs,one_mul]; exact hc.2.1.1 _)
  have h0 : s*c j < C → s*(c j-t*b) < C-t*a := by
    intro hl
    by_contra! hr
    have hp : 0 < a-s*b := by
      by_contra! h
      nlinarith only [hl,hr,mul_nonpos_of_nonneg_of_nonpos ht.1 h]
    have hh : lsrHit X c B C g j ((C-s*c j)/(a-s*b)) :=
      ⟨hj,div_pos (sub_pos.mpr hl) hp,s,hs,hp.ne',rfl⟩
    rcases hn with ⟨_,h⟩|⟨h,_⟩
    · have hf := (lt_div_iff₀ hp).mp (ht.2.trans_le (h _ _ hh))
      linarith
    · exact h j _ hh
  change |c j-t*b| ≤ C-t*a ∧ (|c j-t*b| = C-t*a →
    0 < C-t*a → j ∈ A ∧ lsrSign (c j-t*b) = lsrSign (c j))
  rw [←he]
  rcases eq_or_lt_of_le hle with heq|hlt
  · have h := stSign hs hc.1 heq
    have hm : j ∈ A := by rw [hc.2.2]; exact mem_filter.mpr ⟨mem_univ _,h.1⟩
    have hh := hd j hm
    rw [lsrFlip,lsrSigns,h.2,lsrDotScale] at hh
    change a ≤ s*b at hh
    refine ⟨by nlinarith only [heq,mul_le_mul_of_nonneg_left hh ht.1],?_⟩
    intro e hp
    refine ⟨hm,?_⟩
    exact (stSign hs hp e).2.trans h.2.symm
  · exact ⟨(h0 hlt).le,fun he => ((h0 hlt).ne he).elim⟩

lemma stInside {c c' g : lsrV m} {C T t : ℝ} {A B : lsrA m}
    (hc : lsrInitial c C A) (hn : lsrNext X c B C g T)
    (hb : lsrFace (lsrFlip X (lsrSigns c)) B g) (hsub : B ⊆ A)
    (hd : ∀ j ∈ A, lsrGauge B g ≤ lsrDot (lsrFlip X (lsrSigns c) j) (lsrStepDir X c B g))
    (ht : t ∈ Ico (0:ℝ) T)
    (he : ∀ j, c' j = c j - t*lsrDot (X j) (lsrStepDir X c B g)) :
    ∃ D A', lsrInitial c' D A' ∧ B ⊆ A' ∧ A' ⊆ A ∧
      ∀ j ∈ A', lsrFlip X (lsrSigns c') j = lsrFlip X (lsrSigns c) j := by
  let D := C - t*lsrGauge B g
  have ha := lsrGaugePos hb
  have hp : 0 < D := by
    unfold D
    rcases hn with hh|hh
    · obtain ⟨j,hj⟩ := hh.1
      have hm : (t+T)/2 ∈ Ico (0:ℝ) T := ⟨by linarith [ht.1,ht.2],by linarith [ht.2]⟩
      have hr := (abs_nonneg _).trans (stOut hc (.inl hh) hd hm hj.1).1
      nlinarith only [hr,mul_pos (sub_pos.mpr ht.2) ha]
    · exact sub_pos.mpr ((lt_div_iff₀ ha).mp (ht.2.trans_eq hh.2))
  have hin (j : Fin m) (hj : j ∈ B) : |c' j| = D ∧ lsrSign (c' j) = lsrSign (c j) := by
    have hm := hsub hj
    rw [hc.2.2] at hm
    have hh := (mem_filter.mp hm).2
    have eq := lsrEqual hb hj
    change lsrDot (lsrScale (lsrSign (c j)) (X j)) (lsrStepDir X c B g) = _ at eq
    rw [lsrDotScale] at eq
    apply stSign (lsrFaceSign hb hj) hp
    rw [he]
    change lsrSign (c j)*(c j-t*_) = C-t*_
    rw [mul_sub,rrSignDot,mul_left_comm (lsrSign (c j)) t,eq,hh]
  have ha' (j : Fin m) (hj : j ∈ lsrActive c' D) :
      j ∈ A ∧ lsrSign (c' j) = lsrSign (c j) := by
    by_cases h : j ∈ B
    · exact ⟨hsub h,(hin _ h).2⟩
    have h' := (mem_filter.mp hj).2
    rw [he] at h' ⊢
    exact (stOut hc hn hd ht h).2 h' hp
  refine ⟨D,lsrActive c' D,⟨hp,⟨?_,?_⟩,rfl⟩,?_,fun j h => (ha' j h).1,?_⟩
  · intro j
    by_cases h : j ∈ B
    · exact (hin _ h).1.le
    rw [he]
    exact (stOut hc hn hd ht h).1
  · obtain ⟨j,hj⟩ := hb.ne
    exact ⟨j,(hin _ hj).1⟩
  · exact fun j h => mem_filter.mpr ⟨mem_univ j,(hin _ h).1⟩
  · intro j hj
    simp only [lsrFlip,lsrSigns,(ha' j hj).2]

lemma stLift {Y : lsrX n m} {A B : lsrA m} {g : lsrV m}
    (hb : lsrFace X B g) (hsub : B ⊆ A)
    (hs : lsrSimplex X B (lsrNear X B g))
    (hd : ∀ j ∈ A, lsrGauge B g ≤ lsrDot (X j) (lsrDir X B g))
    (he : ∀ j ∈ A, Y j = X j) :
    lsrConstraints Y A (lsrNear X B g) := by
  have hm (p : lsrV m) : lsrMix Y B p = lsrMix X B p := by
    ext i
    exact sum_congr rfl fun j hj => by rw [he _ (hsub hj)]
  have hn : lsrNear Y B g = lsrNear X B g := by rw [lsrNear,lsrDir,hm]; rfl
  refine ⟨?_,B,g,hsub,⟨hb.ne,?_⟩,hn.symm,?_⟩
  · obtain ⟨p,hp,hq,hr⟩ := hs
    refine ⟨fun j => if j ∈ B then p j else 0,fun j _ => ?_,?_,?_⟩
    · dsimp only
      split
      · exact hp j ‹j ∈ B›
      exact le_rfl
    · rw [sum_ite_mem,Finset.inter_eq_right.mpr hsub,hq]
    · rw [hr,←hm]
      ext i
      unfold lsrMix
      simp only [ite_mul,zero_mul]
      rw [sum_ite_mem,Finset.inter_eq_right.mpr hsub]
  · intro j hj
    rw [he _ (hsub hj),hm]
    exact hb.gram _ hj
  · intro j hj _
    rw [he _ hj,hn,lsrNear,lsrDotScaleR,sq]
    exact mul_le_mul_of_nonneg_left (hd _ hj) (lsrGaugePos hb).le

lemma stNext {k : ℕ} (hr : lsrRun .stage X y P) (hk : k < P.L) :
    lsrNext X (lsrCC X y P k) (P.B k) (P.C k) (P.g k) (P.t k) ∧
    ∃ M, lsrSup (lsrCC X y P (k+1)) M ∧ P.A (k+1) = lsrActive (lsrCC X y P (k+1)) M := by
  obtain ⟨γ,hg,he⟩ := (hr.1.2.2 k hk).2.2.2
  rcases he with ⟨he,_,ha⟩|⟨h,_⟩
  · exact ⟨he.symm ▸ hg,ha⟩
  · cases h

lemma stRoute {k : ℕ} {t : ℝ} (hx : lsrDesign X)
    (hr : lsrRun .stage X y P) (hk : k < P.L) (ht : t ∈ Ico (0:ℝ) (P.t k)) :
    let c := lsrCorr X (y - lsrFit X (lsrRay (P.b k) t (lsrDrift X y P k)))
    ∃ C A a, lsrInitial c C A ∧ 0 < a ∧
      lsrConstraints (lsrFlip X (lsrSigns c)) A (lsrScale a (lsrFit X (lsrDrift X y P k))) := by
  intro c'
  obtain ⟨hc,hs,_,hb,hq⟩ := (hr.1.2.2 k hk).1
  have h : ∃ M, lsrSup (lsrCC X y P k) M ∧ P.A k = lsrActive (lsrCC X y P k) M := by
    cases k with
    | zero => exact hr.1.2.1
    | succ k => exact (stNext hr (Nat.lt_of_succ_lt hk)).2
  obtain ⟨M,hm,ha⟩ := h
  have hi : lsrInitial (lsrCC X y P k) (P.C k) (P.A k) :=
    ⟨hc,hs,(lsrSupUnique hm hs) ▸ ha⟩
  simp only [ite_true] at hq
  obtain ⟨g,p,hg,hp⟩ := hq
  obtain ⟨sub,hsim,hd⟩ := stDir (fun _ hj => lsrFaceUnit hx hg hj) hg hb hp
  have he (j : Fin m) : c' j = lsrCC X y P k j -
      t*lsrDot (X j) (lsrStepDir X (lsrCC X y P k) (P.B k) (P.g k)) := by
    unfold c' lsrCorr
    rw [lsrFitRay,lsrRay,sub_add_eq_sub_sub,lsrDotSub,lsrDotScaleR,lsrDrift,lsrFitD]
    rfl
  obtain ⟨D,A,hi',sub',hs',he'⟩ := stInside hi (stNext hr hk).1 hb sub hd ht he
  refine ⟨D,A,lsrGauge (P.B k) (P.g k),hi',lsrGaugePos hb,?_⟩
  rw [lsrDrift,lsrFitD]
  exact stLift hb sub' hsim (fun j hj => hd _ (hs' hj)) he'

def stLaw (X : lsrX n m) (y : lsrV n) (w : ℝ → lsrV m) (z : ℝ) :=
  let c := lsrCorr X (y-lsrFit X (w z))
  ∃ C A v t, lsrInitial c C A ∧ HasDerivWithinAt w v (Ici z) z ∧
    0 < t ∧ lsrConstraints (lsrFlip X (lsrSigns c)) A (lsrScale t (lsrFit X v))

def stPiece (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) (b : lsrV m) :=
  b = P.b k ∨ ∃ i < k, ∃ t ∈ Icc (0:ℝ) (P.t i), b = lsrRay (P.b i) t (lsrDrift X y P i)

def stArc (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ)
    (Z : ℝ) (w : ℝ → lsrV m) :=
  0 ≤ Z ∧ w 0 = 0 ∧ w Z = P.b k ∧ ContinuousOn w (Icc 0 Z) ∧
    (∀ z ∈ Ico (0:ℝ) Z, stLaw X y w z) ∧ ∀ b, stPiece X y P k b ↔ ∃ z ∈ Icc (0:ℝ) Z, w z = b

lemma stChain {k : ℕ} (hx : lsrDesign X) (hr : lsrRun .stage X y P) (hk : k < P.L)
    (hw : stArc X y P k Z w) : ∃ T u, stArc X y P (k+1) T u := by
  obtain ⟨hZ,h0,hb,hc,hl,him⟩ := hw
  obtain ⟨hp,hk',_⟩ := (hr.1.2.2 k hk).2
  let d := lsrDrift X y P k
  let r := fun z => lsrRay (P.b k) (z-Z) d
  let u := fun z => if z < Z then w z else r z
  have hZ' : Z ≤ Z+P.t k := by linarith
  have hl' (z : ℝ) (hz : z ≤ Z) : u z = w z := by
    rcases hz.eq_or_lt with rfl|hlt
    · ext j
      simp [u,r,lsrRay,lsrScale,hb]
    exact ite_eq_left hlt
  have hr' (z : ℝ) (hz : Z ≤ z) : u z = r z := ite_eq_right (not_lt.mpr hz)
  have ha (t : ℝ) (ht : 0 ≤ t) : u (Z+t) = lsrRay (P.b k) t d := by
    rw [hr' _ (by linarith)]
    simp [r]
  refine ⟨Z+P.t k,u,hZ.trans hZ',(hl' _ hZ).trans h0,(ha _ hp.le).trans hk'.symm,?_,?_,?_⟩
  · rw [←Set.Icc_union_Icc_eq_Icc hZ hZ']
    have hrcont : Continuous r := by
      unfold r lsrRay lsrScale
      fun_prop
    exact (hc.congr (fun z hz => hl' _ hz.2)).union_of_isClosed
      (hrcont.continuousOn.congr (fun z hz => hr' _ hz.1)) isClosed_Icc isClosed_Icc
  · intro z hz
    by_cases h : z < Z
    · obtain ⟨C,A,v,t,hi,hv,ht,hc⟩ := hl z ⟨hz.1,h⟩
      unfold stLaw
      rw [hl' z h.le]
      refine ⟨C,A,v,t,hi,hv.congr_of_eventuallyEq ?_ (hl' z h.le),ht,hc⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with z' hz'
      exact hl' _ (show z' < Z from hz').le
    have hz' := le_of_not_gt h
    have ht : z-Z ∈ Ico (0:ℝ) (P.t k) := ⟨sub_nonneg.mpr hz',by linarith [hz.2]⟩
    obtain ⟨C,A,a,hi,hp',hh⟩ := stRoute hx hr hk ht
    have hd : HasDerivWithinAt r d (Ici z) z := by
      apply hasDerivWithinAt_pi.mpr
      intro i
      simpa only [r,lsrRay,lsrScale,Pi.add_apply,id_eq,one_mul] using
        ((((hasDerivWithinAt_id z (Ici z)).sub_const Z).mul_const (d i)).const_add (P.b k i))
    unfold stLaw
    rw [hr' z hz']
    refine ⟨C,A,d,a,hi,hd.congr_of_eventuallyEq ?_ (hr' z hz'),hp',hh⟩
    filter_upwards [self_mem_nhdsWithin] with z' hz''
    exact hr' _ (hz'.trans hz'')
  · intro b
    have hold : stPiece X y P k b → ∃ z ∈ Icc (0:ℝ) (Z+P.t k), u z = b := by
      intro h
      obtain ⟨z,hz,he⟩ := (him b).mp h
      exact ⟨z,⟨hz.1,hz.2.trans hZ'⟩,(hl' _ hz.2).trans he⟩
    constructor
    · rintro (rfl|⟨i,hi,t,ht,rfl⟩)
      · exact ⟨_,⟨hZ.trans hZ',le_rfl⟩,(ha _ hp.le).trans hk'.symm⟩
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hlt
      · exact ⟨_,⟨by linarith [ht.1],add_le_add_right ht.2 _⟩,ha _ ht.1⟩
      exact hold (.inr ⟨i,hlt,t,ht,rfl⟩)
    · rintro ⟨z,hz,rfl⟩
      rcases le_total Z z with h|h
      · exact .inr ⟨k,Nat.lt_succ_self _,z-Z,⟨sub_nonneg.mpr h,by linarith [hz.2]⟩,hr' _ h⟩
      rcases (him (u z)).mpr ⟨z,⟨hz.1,h⟩,(hl' z h).symm⟩ with he|⟨i,hi,t,ht,he⟩
      · refine .inr ⟨k,Nat.lt_succ_self _,0,⟨le_rfl,hp.le⟩,?_⟩
        rw [he]
        ext i; simp [lsrRay,lsrScale]
      exact .inr ⟨i,Nat.lt_succ_of_lt hi,t,ht,he⟩

lemma stForm (hx : lsrDesign X) (hr : lsrRun .stage X y P)
    (k : ℕ) (hk : k ≤ P.L) : ∃ Z w, stArc X y P k Z w := by
  induction k with
  | zero =>
    refine ⟨0,fun _ => 0,le_rfl,rfl,hr.1.1.symm,continuousOn_const,?_,?_⟩
    · intro z hz
      exact ((not_lt.mpr hz.1) hz.2).elim
    · intro b
      simp [stPiece,hr.1.1,eq_comm]
  | succ k ih =>
    obtain ⟨Z,w,hw⟩ := ih (Nat.le_of_succ_le hk)
    exact stChain hx hr hk hw

theorem solution : Audit.A4038.claim_2 := by
  intro n m X y P hx _ hr
  obtain ⟨Z,w,hZ,h0,hb,hc,hl,him⟩ := stForm hx hr P.L le_rfl
  have he : lsrOLS X y (w Z) := hb.symm ▸ hr.2
  have hw : lsrIdeal X y Z w := ⟨hZ,h0,he,hc,hl⟩
  refine ⟨⟨Z,w,hw,him⟩,?_⟩
  intro Q u hu b
  exact (him b).trans ⟨fun h => stSubset hx hu hw h,fun h => stSubset hx hw hu h⟩

end Sub.S11274
