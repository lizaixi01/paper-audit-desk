import Mathlib
import Audit.A3271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7758

open Audit.A3271 Finset Filter Topology
open scoped Classical
variable {n m : ℕ} {X : LX n m} {y : LV n} {b : ℝ → LV m} {a t u v C D : ℝ}

open MeasureTheory

noncomputable def dotMap (x : lsrV n) : lsrV n →ₗ[ℝ] ℝ where
  toFun y := lsrDot x y
  map_add' a b := by simp [lsrDot,mul_add,sum_add_distrib]
  map_smul' t y := by
    simp [lsrDot,mul_sum]
    apply sum_congr rfl
    intro i _
    ring

noncomputable def correlations (X : lsrX n m) : lsrV n →ₗ[ℝ] lsrV m :=
  LinearMap.pi (fun i => dotMap (X i))

noncomputable def gramIso (X : lsrX n m) (hx : lsrDesign X) : lsrV m ≃ₗ[ℝ] lsrV m :=
  LinearEquiv.ofInjectiveEndo ((correlations X).comp (lrLinear X)) (by
    intro p q eq
    have same (j) (_ : j ∈ (univ : lsrA m)) :
        lsrDot (X j) (lsrFit X p) = lsrDot (X j) (lsrFit X q) := congrFun eq j
    have he := lsrSpanUnique (show lsrSpans X univ (lsrFit X p) from ⟨p,rfl⟩)
      (show lsrSpans X univ (lsrFit X q) from ⟨q,rfl⟩) same
    exact funext (fun j => hx.2.2 univ p q he j (mem_univ j)))

noncomputable def inverseG (X : lsrX n m) (hx : lsrDesign X) : lsrV m →ₗ[ℝ] lsrV m :=
  (gramIso X hx).symm.toLinearMap

theorem invCorr (hx : lsrDesign X) (p : lsrV m) :
    inverseG X hx (lsrCorr X (lsrFit X p)) = p :=
  (gramIso X hx).symm_apply_apply p

theorem twoSquares {s : ℝ} (hs : |s| = 1) : s*s = 1 := by
  rw [←sq,←sq_abs,hs,one_pow]

theorem pcInverse (hx : lsrDesign X) (pc : lsrPC X) {s : lsrV m} (hs : ∀ i, |s i| = 1)
    (j : Fin m) : 0 < s j * inverseG X hx s j := by
  let b := inverseG X hx s
  let p := fun i => s i * b i
  have eq : lsrMix (lsrFlip X s) univ p = lsrFit X b := by
    funext k
    apply sum_congr rfl
    intro i _
    change s i * b i * (s i * X i k) = b i * X i k
    linear_combination b i * X i k * twoSquares (hs i)
  have face : lsrFace (lsrFlip X s) univ p := by
    refine ⟨⟨j,mem_univ _⟩,?_⟩
    intro i _
    have corr : lsrCorr X (lsrFit X b) = s := (gramIso X hx).apply_symm_apply s
    rw [eq,lsrFlip,lsrDotScale]
    change s i * lsrCorr X (lsrFit X b) i = 1
    rw [corr,twoSquares (hs i)]
  exact pc univ s p (fun i _ => hs i) face j (mem_univ _)

theorem invExpansion (H : lsrV m →ₗ[ℝ] lsrV m) (v : lsrV m) (i : Fin m) :
    H v i = ∑ j, H (lsrBasis m j) i * v j := by
  have e : (∑ j, v j • lsrBasis m j) = v := by
    ext j
    simp [lsrBasis]
  have h := congrArg (fun x => H x i) e
  simp only [map_sum,map_smul] at h
  rw [Finset.sum_apply] at h
  exact h.symm.trans (sum_congr rfl (fun j _ => mul_comm _ _))

theorem componentBound (v : lsrV m) (j : Fin m) : |v j| ≤ ‖v‖ := by
  simpa using norm_le_pi_norm v j

noncomputable def signCube (b : Fin m → Bool) : lsrV m := fun i => if b i then 1 else -1

theorem cubeSign (b : Fin m → Bool) (i : Fin m) : |signCube b i| = 1 := by
  unfold signCube; split <;> simp

-- The full signed positive-cone condition gives a uniform strict diagonal
-- dominance bound. At a largest component of v, compare against a corner
-- of the unit cube minimizing the off-diagonal contribution.
theorem dominance (hx : lsrDesign X) (pc : lsrPC X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : lsrV m) i (s : ℝ), |s| = 1 → s * v i = ‖v‖ →
      δ * ‖v‖ ≤ s * inverseG X hx v i := by
  let H := inverseG X hx
  let f := fun q : (Fin m → Bool) × Fin m => signCube q.1 q.2 * H (signCube q.1) q.2
  obtain ⟨q,_,low⟩ := exists_min_image univ f ⟨(fun _ => true,⟨0,hx.1⟩),mem_univ _⟩
  refine ⟨f q,pcInverse hx pc (cubeSign q.1) q.2,?_⟩
  intro v i s hs peak
  let row := fun j => s * H (lsrBasis m j) i
  let b := fun j => if j=i then decide (0 < s) else decide (row j ≤ 0)
  have bi : signCube b i = s := by
    rcases (abs_eq one_pos.le).mp hs with rfl|rfl <;> norm_num [signCube,b]
  have mini := low (b,i) (mem_univ _)
  change f q ≤ signCube b i * H (signCube b) i at mini
  rw [bi] at mini
  apply le_trans (mul_le_mul_of_nonneg_right mini (norm_nonneg _))
  change s * H (signCube b) i * ‖v‖ ≤ s * H v i
  rw [invExpansion,invExpansion H v,mul_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : j=i
  · subst j
    rw [bi,←peak]
    exact le_of_eq (by linear_combination s * H (lsrBasis m i) i * v i * twoSquares hs)
  rw [←mul_assoc s,←mul_assoc s (H (lsrBasis m j) i),mul_assoc]
  change row j * (signCube b j * ‖v‖) ≤ row j * v j
  rcases le_or_gt (row j) 0 with hn | hp
  · apply mul_le_mul_of_nonpos_left _ hn
    simpa [signCube,b,h,hn] using (abs_le.mp (componentBound v j)).2
  · apply mul_le_mul_of_nonneg_left _ hp.le
    simpa [signCube,b,h,not_le.mpr hp] using (abs_le.mp (componentBound v j)).1

def fitsAt (k : ℕ) (b c : lsrV m) (C : ℝ) :=
  0 ≤ C ∧ (∀ i, |c i| ≤ C ∧ c i*b i = C*|b i|) ∧
    (lsrSupport b).card ≤ k ∧ (C = 0 ∨ k < (lsrActive c C).card)

theorem signOfFit {c x s : ℝ} (hs : |s| = 1) (eq : c*x = C*|x|)
    (lt : -C < s*c) : 0 ≤ s*x := by
  by_contra! neg
  have norm : |x| = -(s*x) := by rw [←abs_of_neg neg,abs_mul,hs,one_mul]
  rw [norm] at eq
  have hd := mul_lt_mul_of_neg_right lt neg
  rw [mul_mul_mul_comm s c s x,twoSquares hs,one_mul] at hd
  linarith

theorem signedBound7 {s x : ℝ} (hs : |s| = 1) (h : |x| ≤ C) : -C ≤ s*x ∧ s*x ≤ C := by
  apply abs_le.mp
  rwa [abs_mul,hs,one_mul]

theorem peakExists (v : lsrV m) (h : 0 < m) : ∃ i s, |s| = 1 ∧ s*v i = ‖v‖ := by
  obtain ⟨i,_,big⟩ := exists_max_image univ (fun j => |v j|) ⟨⟨0,h⟩,mem_univ _⟩
  have eq := le_antisymm (componentBound v i)
    ((pi_norm_le_iff_of_nonneg (abs_nonneg (v i))).mpr (fun j => by simpa using big j (mem_univ j)))
  rcases le_total 0 (v i) with pos|neg
  · exact ⟨i,1,abs_one,by simpa [abs_of_nonneg pos] using eq⟩
  · exact ⟨i,-1,by norm_num,by simpa [abs_of_nonpos neg] using eq⟩

-- At a maximum of the correlation difference, either both sign constraints
-- point the right way or we use a tied index missing from the second support.
theorem peak (k : ℕ) {p q c d : lsrV m} (hm : 0 < m)
    (hp : fitsAt k p c C) (hq : fitsAt k q d D) (le : D ≤ C)
    (pos : 0 < ‖c-d‖) :
    ∃ i s, |s| = 1 ∧ s*(c-d) i = ‖c-d‖ ∧ 0 ≤ s*(p-q) i := by
  by_cases h : C-D < ‖c-d‖
  · obtain ⟨i,s,hs,eq⟩ := peakExists (c-d) hm
    refine ⟨i,s,hs,eq,?_⟩
    have bd := signedBound7 hs (hq.2.1 i).1
    have bc := signedBound7 hs (hp.2.1 i).1
    rw [Pi.sub_apply,mul_sub] at eq ⊢
    have ppos := signOfFit hs (hp.2.1 i).2 (by linarith)
    have qneg := signOfFit (show |-s|=1 by rw [abs_neg,hs]) (hq.2.1 i).2 (by linarith)
    linarith
  · have cp : 0 < C := by linarith [hq.1]
    have many := hp.2.2.2.resolve_left cp.ne'
    have missing : ¬ lsrActive c C ⊆ lsrSupport q :=
      fun sub => many.not_ge ((card_le_card sub).trans hq.2.2.1)
    obtain ⟨i,hi,nq⟩ := not_subset.mp missing
    have hc : |c i| = C := (mem_filter.mp hi).2
    have zero : q i = 0 := by simpa [lsrSupport] using nq
    obtain ⟨s,hs,he⟩ : ∃ s : ℝ, |s|=1 ∧ s*c i=C := by
      rcases le_total 0 (c i) with l|l
      · exact ⟨1,abs_one,by simpa [abs_of_nonneg l] using hc⟩
      · exact ⟨-1,by norm_num,by simpa [abs_of_nonpos l] using hc⟩
    have bound := (signedBound7 hs (hq.2.1 i).1).2
    have top := (signedBound7 hs (componentBound (c-d) i)).2
    refine ⟨i,s,hs,le_antisymm top ?_,?_⟩
    · rw [Pi.sub_apply,mul_sub]
      linarith
    · rw [Pi.sub_apply,zero,sub_zero]
      exact signOfFit hs (hp.2.1 i).2 (by linarith)

theorem compareFits {k : ℕ} {p q c d : lsrV m} {z : lsrV n} {δ : ℝ}
    (hx : lsrDesign X)
    (dom : ∀ (v : lsrV m) i (s : ℝ), |s| = 1 → s * v i = ‖v‖ → δ * ‖v‖ ≤ s * inverseG X hx v i)
    (hp : fitsAt k p c C) (hq : fitsAt k q d D) (le : D ≤ C)
    (cp : c = lsrCorr X (y - lsrFit X p)) (cq : d = lsrCorr X (z - lsrFit X q)) :
    δ * ‖c-d‖ ≤ ‖inverseG X hx (lsrCorr X (y-z))‖ := by
  rcases (norm_nonneg (c-d)).eq_or_lt with eq|pos
  · rw [←eq,mul_zero]
    exact norm_nonneg _
  obtain ⟨i,s,hs,e,sign⟩ := peak k hx.1 hp hq le pos
  have h := dom (c-d) _ _ hs e
  have identity : inverseG X hx (c-d) =
      inverseG X hx (lsrCorr X (y-z)) - (p-q) := by
    rw [cp,cq]
    change inverseG X hx (correlations X _ - correlations X _) =
      inverseG X hx (correlations X _) - (p-q)
    rw [←map_sub,show y-lsrFit X p-(z-lsrFit X q) = y-z-(lsrFit X p-lsrFit X q) by abel,
        map_sub, map_sub (correlations X) (lsrFit X p), map_sub, map_sub (inverseG X hx)]
    rw [show correlations X = lsrCorr X from rfl]
    rw [invCorr hx,invCorr hx]
  rw [identity,Pi.sub_apply,mul_sub] at h
  exact le_trans (by linarith : δ * ‖c-d‖ ≤ s * inverseG X hx (lsrCorr X (y-z)) i)
    (signedBound7 hs (componentBound _ i)).2

theorem recovered (hx : lsrDesign X) {p c : lsrV m}
    (hc : c = lsrCorr X (y-lsrFit X p)) :
    inverseG X hx (correlations X y-c) = p := by
  rw [hc]
  change inverseG X hx (correlations X y-correlations X (y-lsrFit X p)) = p
  rw [←map_sub,sub_sub_cancel]
  exact invCorr hx p

theorem fitLip (hx : lsrDesign X) (pc : lsrPC X) {k : ℕ} {f : lsrV n → lsrV n}
    (data : ∀ y, ∃ b C, f y = lsrFit X b ∧ fitsAt k b (lsrCorr X (y-lsrFit X b)) C) :
    ∃ K, LipschitzWith K f := by
  choose p M eq cert using data
  let c := fun y => lsrCorr X (y-lsrFit X (p y))
  let H := (inverseG X hx).toContinuousLinearMap
  let R := (correlations X).toContinuousLinearMap
  let T := (lrLinear X).toContinuousLinearMap
  let W := H.comp R
  obtain ⟨δ,hδ,dom⟩ := dominance hx pc
  have cont : LipschitzWith ⟨‖W‖ / δ,div_nonneg (norm_nonneg _) hδ.le⟩ c := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro y z
    have bound : δ * ‖c y - c z‖ ≤ ‖W‖ * ‖y-z‖ := by
      rcases le_total (M z) (M y) with le|le
      · exact (compareFits hx dom (cert y) (cert z) le rfl rfl).trans (W.le_opNorm _)
      · rw [norm_sub_rev,norm_sub_rev y z]
        exact (compareFits hx dom (cert z) (cert y) le rfl rfl).trans (W.le_opNorm _)
    change ‖c y - c z‖ ≤ ‖W‖/δ * ‖y-z‖
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ,mul_comm _ δ]
    exact bound
  have formula : f = fun y => T (H (R y-c y)) := by
    funext y
    change f y = lsrFit X (inverseG X hx (correlations X y-c y))
    rw [recovered hx (p := p y) (y := y) rfl,eq]
  rw [formula]
  exact ⟨_,T.lipschitzWith.comp (H.lipschitzWith.comp (R.lipschitzWith.sub cont))⟩

theorem unitCorr {x : ℝ} (h : |x| = C) (hc : 0 < C) :
    |lsrSign x| = 1 ∧ lsrSign x * x = C := by
  rcases lt_trichotomy x 0 with lt|eq|lt
  · simpa [lsrSign,lt,abs_of_neg lt] using h
  · rw [eq,abs_zero] at h
    exact (hc.ne h).elim
  · simpa [lsrSign,lt,not_lt.mpr lt.le,abs_of_pos lt] using h

theorem staysInside {A : lsrA m} {c g : lsrV m}
    (hc : lsrInitial c C A) (next : lsrNext X c A C g t)
    {j : Fin m} (nj : j ∉ A) {s : ℝ} (hs : |s|=1) (ht : 0 < t) :
    s*(c j - t*lsrDot (X j) (lsrStepDir X c A g)) ≤ C - t*lsrGauge A g := by
  have lt : |c j| < C := lt_of_le_of_ne (hc.2.1.1 _) (fun eq =>
    nj (hc.2.2.symm ▸ mem_filter.mpr ⟨mem_univ _,eq⟩))
  have pos : 0 < C-s*c j := sub_pos.mpr (lt_of_le_of_lt
    (le_trans (le_abs_self _) (by rw [abs_mul,hs,one_mul])) lt)
  let d := lsrGauge A g - s * lsrDot (X j) (lsrStepDir X c A g)
  have bd : t*d ≤ C-s*c j := by
    rcases le_or_gt d 0 with neg|hp
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le neg).trans pos.le
    have hit : lsrHit X c A C g j ((C-s*c j)/d) := ⟨nj,div_pos pos hp,s,hs,hp.ne',rfl⟩
    rcases next with ⟨_,least⟩|⟨no,_⟩
    · exact (le_div_iff₀ hp).mp (least _ _ hit)
    · exact (no j _ hit).elim
  unfold d at bd
  linarith

theorem nextResidual {A : lsrA m} {c e g : lsrV m}
    (hc : lsrInitial c C A) (next : lsrNext X c A C g t)
    (face : lsrFace (lsrFlip X (lsrSigns c)) A g) (ht : 0 < t)
    (he : ∀ j, e j = c j - t*lsrDot (X j) (lsrStepDir X c A g)) :
    let D := C - t * lsrGauge A g
    lsrSup e D ∧ A ⊆ lsrActive e D ∧ ∀ j ∈ A, lsrSigns c j * e j = D := by
  intro D
  have outside (j) (nj : j ∉ A) : |e j| ≤ D := by
    have h1 := staysInside hc next nj abs_one ht
    have h2 := staysInside hc next nj (show |(-1:ℝ)| = 1 by norm_num) ht
    rw [he]
    unfold D
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have nonneg : 0 ≤ D := by
    by_cases full : A = univ
    · rcases next with ⟨⟨j,h⟩,_⟩|⟨_,eq⟩
      · exact (h.1 (full.symm ▸ mem_univ _)).elim
      · simp only [D,eq,div_mul_cancel₀ _ (lsrGaugePos face).ne',sub_self,le_refl]
    · obtain ⟨j,nj⟩ : ∃ j, j ∉ A := by
        by_contra! all
        exact full (eq_univ_of_forall all)
      exact (abs_nonneg _).trans (outside _ nj)
  have signed (j) (hj : j ∈ A) : lsrSigns c j * e j = D := by
    have eq : |c j| = C := by rw [hc.2.2] at hj;exact (mem_filter.mp hj).2
    have h : lsrSigns c j * c j = C := (unitCorr eq hc.1).2
    have heq := lsrEqual face hj
    rw [lsrFlip,lsrDotScale] at heq
    rw [he,lsrStepDir,mul_sub,h,mul_left_comm,heq]
  have onFace (j) (hj : j ∈ A) : |e j| = D := by
    have h := congrArg abs (signed _ hj)
    rwa [abs_mul,lsrFaceSign face hj,one_mul,abs_of_nonneg nonneg] at h
  obtain ⟨j,hj⟩ := face.ne
  refine ⟨⟨?_,j,onFace _ hj⟩,fun _ hi => mem_filter.mpr ⟨mem_univ _,onFace _ hi⟩,signed⟩
  intro i
  by_cases hi : i ∈ A
  · exact (onFace _ hi).le
  · exact outside _ hi

theorem signedStep {x c d s r : ℝ} (hs : |s|=1) (pos : 0 < C) (old : c*x = C*|x|)
    (ec : s*c=C) (ed : s*d=D) (inc : 0 < r) :
    d * (x+r*s) = D * |x+r*s| := by
  have nn := signOfFit hs old (by linarith)
  have h : |x+r*s| = s*(x+r*s) := by
    have good : 0 ≤ s*(x+r*s) := by rw [mul_add,mul_left_comm s r,twoSquares hs,mul_one];linarith
    rw [←abs_of_nonneg good,abs_mul,hs,one_mul]
  rw [h,←ed,←mul_assoc,show s*d*s=d by rw [mul_right_comm,twoSquares hs,one_mul]]

variable {P : lsrTrack n m} {k : ℕ}

def compatible (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) :=
  ∃ C, lsrSup (lsrCC X y P k) C ∧
    (∀ j, lsrCC X y P k j * P.b k j = C*|P.b k j|) ∧
    lsrSupport (P.b k) ⊆ P.A k ∧ P.A k = lsrActive (lsrCC X y P k) C

theorem advance (pc : lsrPC X)
    (data : lsrChoose lsrMode.ordinary X y P k ∧ lsrTransition lsrMode.ordinary X y P k) (old : compatible X y P k) :
    compatible X y P (k+1) ∧ P.A k ⊆ P.A (k+1) ∧ lsrSupport (P.b (k+1)) ⊆ P.A k := by
  let c := lsrCC X y P k
  let e := lsrCC X y P (k+1)
  let A := P.A k
  let g := P.g k
  let t := P.t k
  let D := P.C k - t*lsrGauge A g
  obtain ⟨⟨hpos,hcap,_,hface,same⟩,ht,jump,w,next,branch⟩ := data
  have same : P.B k = P.A k := same
  obtain ⟨eqW,_,M,sup,active⟩ := branch.resolve_right (by simp)
  rw [←eqW,same] at next
  rw [same] at hface
  obtain ⟨C,hC,signs,supp,cur⟩ := old
  rw [lsrSupUnique hC hcap] at signs cur
  have hc : lsrInitial c (P.C k) A := ⟨hpos,hcap,cur⟩
  have hf : lsrFace (lsrFlip X (lsrSigns c)) A g := hface
  have drift : lsrDrift X y P k = lsrD (lsrSigns c) A g := by rw [lsrDrift,same]
  have eq (j) : e j = c j - t*lsrDot (X j) (lsrStepDir X c A g) := by
    unfold e lsrCC
    rw [jump,drift,lsrFitRay,lsrFitD,lsrRay,←sub_sub,lsrCorr,lsrDotSub,lsrDotScaleR]
    rfl
  obtain ⟨hs,sub,ed⟩ := nextResidual hc next hf ht eq
  rw [lsrSupUnique sup hs] at active
  have monotone : P.A k ⊆ P.A (k+1) := by rw [active]; exact sub
  have vanish (j) (nj : j ∉ A) : P.b (k+1) j = 0 := by
    have z : P.b k j = 0 := by
      by_contra h
      exact nj (supp (mem_filter.mpr ⟨mem_univ _,h⟩))
    rw [jump,drift]
    simp [lsrRay,lsrScale,lsrD,nj,z]
  have inside : lsrSupport (P.b (k+1)) ⊆ P.A k := by
    intro j hj
    by_contra nj
    exact (mem_filter.mp hj).2 (vanish _ nj)
  refine ⟨⟨D,hs,?_,inside.trans monotone,active⟩,monotone,inside⟩
  intro j
  by_cases hj : j ∈ A
  · have eqc : |c j| = P.C k := by rw [hc.2.2] at hj;exact (mem_filter.mp hj).2
    have pos : 0 < t*lsrW A g j := mul_pos ht
      (mul_pos (lsrGaugePos hf) (pc _ _ _ (fun _ hi => lsrFaceSign hf hi) hf _ hj))
    have step : P.b (k+1) j = P.b k j + (t*lsrW A g j) * lsrSigns c j := by
      rw [jump,drift]
      simp [lsrRay,lsrScale,lsrD,hj,t]
      ring
    rw [step]
    exact signedStep (lsrFaceSign hf hj) hc.1 (signs j) (unitCorr eqc hc.1).2 (ed _ hj) pos
  · simp [vanish _ hj]

theorem trackGood (pc : lsrPC X) (run : lsrRun lsrMode.ordinary X y P)
    (hk : k ≤ P.L) : compatible X y P k := by
  induction k with
  | zero =>
    obtain ⟨M,hM,act⟩ := run.1.2.1
    refine ⟨M,hM,?_,?_,act⟩
    · simp [run.1.1]
    · simp [run.1.1,lsrSupport]
  | succ k ih => exact (advance pc (run.1.2.2 _ hk) (ih (Nat.le_of_succ_le hk))).1

theorem nested (pc : lsrPC X) (run : lsrRun lsrMode.ordinary X y P)
    {i j : ℕ} (le : i ≤ j) (hj : j ≤ P.L) : P.A i ⊆ P.A j := by
  induction j, le using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih =>
    have lt : j < P.L := hj
    exact (ih lt.le).trans (advance pc (run.1.2.2 _ lt) (trackGood pc run lt.le)).2.1

theorem cutCriterion (pc : lsrPC X) (run : lsrRun lsrMode.ordinary X y P)
    (k : ℕ) {i : ℕ} (hi : i < P.L) :
    i < lsrCut P k ↔ (P.A i).card ≤ k := by
  let S := (range P.L).filter (fun j => (P.A j).card ≤ k)
  change i < S.card ↔ _
  constructor
  · intro lt
    by_contra! big
    have sub : S ⊆ range i := by
      intro j hj
      obtain ⟨hl,small⟩ := mem_filter.mp hj
      rw [mem_range] at hl ⊢
      by_contra! le
      exact big.not_ge ((card_le_card (nested pc run le hl.le)).trans small)
    exact lt.not_ge ((card_le_card sub).trans_eq (card_range _))
  · intro le
    have sub : range (i+1) ⊆ S := by
      intro j hj
      rw [mem_range] at hj
      have hji := Nat.le_of_lt_succ hj
      exact mem_filter.mpr ⟨mem_range.mpr (hji.trans_lt hi),
        (card_le_card (nested pc run hji hi.le)).trans le⟩
    exact (card_range (i+1)).symm.trans_le (card_le_card sub)

theorem atCut (pc : lsrPC X) (run : lsrRun lsrMode.ordinary X y P) (k : ℕ) :
    ∃ C, fitsAt k (P.b (lsrCut P k)) (lsrCC X y P (lsrCut P k)) C := by
  let i := lsrCut P k
  have le : i ≤ P.L := (card_le_card (filter_subset _ _)).trans_eq (card_range P.L)
  obtain ⟨C,hC,signs,_⟩ := trackGood pc run le
  obtain ⟨j,hj⟩ := hC.2
  refine ⟨C,(abs_nonneg _).trans_eq hj,fun q => ⟨hC.1 _,signs q⟩,?_,?_⟩
  · by_cases h : i = 0
    · change (lsrSupport (P.b i)).card ≤ k
      simp [h,run.1.1,lsrSupport]
    · have hi : i-1 < i := by omega
      have step := advance pc (run.1.2.2 _ (hi.trans_le le)) (trackGood pc run (hi.trans_le le).le)
      have sub := step.2.2
      rw [show i-1+1=i by omega] at sub
      exact (card_le_card sub).trans ((cutCriterion pc run k (hi.trans_le le)).mp hi)
  · rcases lt_or_eq_of_le le with lt|eq
    · have big : k < (P.A i).card := lt_of_not_ge (fun h =>
        (lt_irrefl i) ((cutCriterion pc run k lt).mpr h))
      have subset := ((run.1.2.2 i lt).1).2.2.1
      rw [lsrSupUnique (run.1.2.2 i lt).1.2.1 hC] at subset
      exact Or.inr (big.trans_le (card_le_card subset))
    · rw [eq,lsrCC,run.2 j,abs_zero] at hj
      exact Or.inl hj.symm

-- Under positive cones, projection in stagewise mode fixes the full
-- direction. In Lasso mode each nonzero drift points away from zero.
theorem fullChoice (hx : lsrDesign X) (pc : lsrPC X) {mode : lsrMode}
    (h : lsrChoose mode X y P k) : P.B k = P.A k := by
  obtain ⟨_,_,_,_,choice⟩ := h
  split at choice
  · obtain ⟨g,p,hg,hp⟩ := choice
    let Y := lsrFlip X (lsrSigns (lsrCC X y P k))
    let w := lsrW (P.A k) g
    let z := lsrMix Y (P.A k) w
    have pos : ∀ i ∈ P.A k, 0 < w i :=
      fun i hi => mul_pos (lsrGaugePos hg) (pc _ _ _ (fun _ h => lsrFaceSign hg h) hg i hi)
    have le : lsrLoss (z-lsrMix Y (P.A k) p) ≤ lsrLoss (z-z) :=
      hp.2.2.2 z ⟨w,fun i hi => (pos i hi).le,rfl⟩
    rw [sub_self,show lsrLoss (0 : lsrV n) = 0 by simp [lsrLoss,lsrDot]] at le
    have same := sub_eq_zero.mp (lsrLossZero _ (le_antisymm le (lsrZero _)))
    have eq : ∀ i ∈ P.A k, w i = p i := lsrFaceInject hx hg same
    rw [hp.2.1]
    exact filter_true_of_mem (fun i hi => (eq i hi) ▸ pos i hi)
  · exact choice

theorem noBreak (pc : lsrPC X) {mode : lsrMode} (h : lsrChoose mode X y P k)
    (same : P.B k = P.A k) (good : compatible X y P k) (j : Fin m) (r : ℝ) :
    ¬lsrCross (P.b k) (lsrDrift X y P k) j r := by
  rintro ⟨nz,eq,pos⟩
  obtain ⟨hc,hs,sub,hf,_⟩ := h
  obtain ⟨C,hC,rule,_⟩ := good
  rw [lsrSupUnique hC hs] at rule
  rw [same] at hf
  have hj : j ∈ P.A k := by
    by_contra h
    exact nz (by simp [lsrDrift,same,lsrD,h])
  have he : |lsrCC X y P k j| = P.C k := (mem_filter.mp (sub hj)).2
  obtain ⟨ha,ec⟩ := unitCorr he hc
  let s := lsrSigns (lsrCC X y P k) j
  change s * lsrCC X y P k j = P.C k at ec
  have nn : 0 ≤ s * P.b k j := signOfFit ha (rule j) (by linarith)
  have wt : 0 < lsrW (P.A k) (P.g k) j :=
    mul_pos (lsrGaugePos hf) (pc _ _ _ (fun _ hi => lsrFaceSign hf hi) hf j hj)
  have dr : 0 < s * lsrDrift X y P k j := by
    rw [lsrDrift,same,lsrD,ite_eq_left hj,←mul_assoc,show s*s=1 from twoSquares ha,one_mul]
    exact wt
  have cross := (lsrRayBreak (P.b k) (lsrDrift X y P k) j nz r).mpr eq
  change P.b k j + r * lsrDrift X y P k j = 0 at cross
  have e := congrArg (s*·) cross
  rw [mul_add,mul_left_comm s r,mul_zero] at e
  exact (add_pos_of_nonneg_of_pos nn (mul_pos pos dr)).ne' e

theorem ordinaryOf (hx : lsrDesign X) (pc : lsrPC X) {mode : lsrMode}
    (run : lsrRun mode X y P) : lsrRun lsrMode.ordinary X y P := by
  let valid := fun k => lsrChoose lsrMode.ordinary X y P k ∧
    lsrTransition lsrMode.ordinary X y P k
  have step (k) (hk : k < P.L) (h : compatible X y P k) : valid k := by
    obtain ⟨choose,ht,jump,g,next,branch⟩ := run.1.2.2 _ hk
    have eq := fullChoice hx pc choose
    refine ⟨⟨choose.1,choose.2.1,choose.2.2.1,choose.2.2.2.1,eq⟩,ht,jump,g,next,?_⟩
    rcases branch with ⟨e,_,stop⟩|⟨_,_,j,hj,_⟩
    · exact Or.inl ⟨e,by simp,stop⟩
    · exact (noBreak pc choose eq h j _ hj.1).elim
  have compat (k) (hk : k ≤ P.L) : compatible X y P k := by
    induction k with
    | zero =>
      obtain ⟨M,hM,e⟩ := run.1.2.1
      exact ⟨M,hM,by simp [run.1.1],by simp [run.1.1,lsrSupport],e⟩
    | succ k ih =>
      have prev := ih (Nat.le_of_succ_le hk)
      exact (advance pc (step k hk prev) prev).1
  exact ⟨⟨run.1.1,run.1.2.1,fun i hi => step i hi (compat i hi.le)⟩,run.2⟩

theorem sameModes (hx : lsrDesign X) (pc : lsrPC X)
    {Q : lsrTrack n m} {mode mode' : lsrMode}
    (p : lsrRun mode X y P) (q : lsrRun mode' X y Q) : lsrSamePath X y P Q := by
  have clean {R : lsrTrack n m} {d : lsrMode} (h : lsrRun d X y R) : lsrClean X y R :=
    lsrCleanOfRun (ordinaryOf hx pc h) (by decide) (fun i hi => fullChoice hx pc (h.1.2.2 i hi).1)
  exact fun _ => ⟨lsrCleanAlong hx (clean p) (clean q),lsrCleanAlong hx (clean q) (clean p)⟩

-- A k-step fit satisfies k signed residual equations and has coefficients
-- supported on a k-set. Include all completions by tied zero coefficients.
abbrev Region (m k : ℕ) := {p : lsrA m × Option (Fin m) × (Fin m → Bool) //
  p.1.card = k ∧ ∀ j, p.2.1 = some j → j ∉ p.1}

noncomputable def refForm (r : Option (Fin m)) : lsrV m →ₗ[ℝ] ℝ :=
  match r with
  | none => 0
  | some j => LinearMap.proj j

noncomputable def constraints (X : lsrX n m) (w : Region m k) : lsrV n →ₗ[ℝ] lsrV m :=
  LinearMap.pi fun i => if i ∈ w.val.1 then dotMap (X i) -
    (signCube w.val.2.2 i) • (refForm w.val.2.1).comp (correlations X) else 0

noncomputable def system (X : lsrX n m) (w : Region m k) : lsrV m →ₗ[ℝ] lsrV m :=
  LinearMap.pi fun i => if i ∈ w.val.1 then
    (LinearMap.proj i).comp ((constraints X w).comp (lrLinear X)) else LinearMap.proj i

theorem systemRow (X : lsrX n m) (w : Region m k) (p : lsrV m) (i : Fin m) :
    system X w p i = if i ∈ w.val.1 then constraints X w (lsrFit X p) i else p i := by
  by_cases h : i ∈ w.val.1
  · simp only [system,LinearMap.pi_apply,ite_eq_left h];rfl
  · simp only [system,LinearMap.pi_apply,ite_eq_right h];rfl

theorem constraintRow (X : lsrX n m) (w : Region m k) (z : lsrV n) (i : Fin m) :
    constraints X w z i = if i ∈ w.val.1 then
      lsrCorr X z i - signCube w.val.2.2 i * refForm w.val.2.1 (lsrCorr X z) else 0 := by
  by_cases h : i ∈ w.val.1
  · simp only [constraints,LinearMap.pi_apply,ite_eq_left h];rfl
  · simp only [constraints,LinearMap.pi_apply,ite_eq_right h];rfl

theorem systemInjective (hx : lsrDesign X) (pc : lsrPC X) (w : Region m k) :
    Function.Injective (system X w) := by
  rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p hp
  let c := lsrCorr X (lsrFit X p)
  have row (i) := congrFun hp i
  have outside (i) (hi : i ∉ w.val.1) : p i = 0 := by
    simpa only [systemRow,ite_eq_right hi,Pi.zero_apply] using row i
  have inside (i) (hi : i ∈ w.val.1) : |c i| = |refForm w.val.2.1 c| := by
    have h := row i
    rw [systemRow,ite_eq_left hi,constraintRow,ite_eq_left hi,Pi.zero_apply,sub_eq_zero] at h
    change c i = signCube w.val.2.2 i * refForm w.val.2.1 c at h
    rw [h,abs_mul,cubeSign,one_mul]
  by_cases zero : c = 0
  · rw [← invCorr hx p,show lsrCorr X (lsrFit X p) = 0 from zero,map_zero]
  have norm := norm_pos_iff.mpr zero
  obtain ⟨i,s,hs,peak'⟩ := peakExists c hx.1
  obtain ⟨j,nj,absj⟩ : ∃ j, j ∉ w.val.1 ∧ |c j| = ‖c‖ := by
    have abs : |c i| = ‖c‖ := by
      have eq := congrArg abs peak'
      rwa [abs_mul,hs,one_mul,abs_of_nonneg norm.le] at eq
    by_cases hi : i ∈ w.val.1
    · rw [inside _ hi] at abs
      cases h : w.val.2.1 with
      | none => rw [h,refForm,LinearMap.zero_apply,abs_zero] at abs;exact (norm.ne abs).elim
      | some j => rw [h] at abs;exact ⟨j,w.property.2 j h,abs⟩
    · exact ⟨i,hi,abs⟩
  obtain ⟨δ,dpos,dom⟩ := dominance hx pc
  have signs := unitCorr absj norm
  have le := dom c j _ signs.1 signs.2
  change δ * ‖c‖ ≤ _ * inverseG X hx (lsrCorr X (lsrFit X p)) j at le
  rw [invCorr hx,outside _ nj,mul_zero] at le
  exact ((mul_pos dpos norm).not_ge le).elim

noncomputable def solveRegion (hx : lsrDesign X) (pc : lsrPC X) (w : Region m k) :
    lsrV n →ₗ[ℝ] lsrV m :=
  (LinearEquiv.ofInjectiveEndo (system X w) (systemInjective hx pc w)).symm.toLinearMap.comp
    (constraints X w)

theorem solves (hx : lsrDesign X) (pc : lsrPC X) (w : Region m k) (y : lsrV n) :
    system X w (solveRegion hx pc w y) = constraints X w y :=
  (LinearEquiv.ofInjectiveEndo (system X w) (systemInjective hx pc w)).apply_symm_apply _

theorem fitsRegion (hx : lsrDesign X) (pc : lsrPC X) (hk : k ≤ m)
    {p : lsrV m} (h : fitsAt k p (lsrCorr X (y-lsrFit X p)) C) :
    ∃ w : Region m k, solveRegion hx pc w y = p := by
  let c := lsrCorr X (y-lsrFit X p)
  let T := lsrActive c C
  have inc : lsrSupport p ⊆ T := by
    intro i hi
    have nz := (mem_filter.mp hi).2
    have eq := congrArg abs (h.2.1 i).2
    rw [abs_mul,abs_mul,abs_of_nonneg h.1,abs_abs] at eq
    exact mem_filter.mpr ⟨mem_univ _,mul_right_cancel₀ (abs_pos.mpr nz).ne' eq⟩
  have many : k ≤ T.card := by
    rcases h.2.2.2 with zero|lt
    · have all : T = univ := by
        apply eq_univ_of_forall
        intro i
        exact mem_filter.mpr ⟨mem_univ _,le_antisymm (h.2.1 i).1
          (zero.symm ▸ abs_nonneg (c i))⟩
      rwa [all,card_univ,Fintype.card_fin]
    · exact lt.le
  obtain ⟨A,ha,sub,card⟩ := exists_subsuperset_card_eq inc h.2.2.1 many
  obtain ⟨r,hr,absr⟩ : ∃ r, (∀ j, r = some j → j ∉ A) ∧ |refForm r c| = C := by
    rcases h.2.2.2 with zero|lt
    · exact ⟨none,by simp,by simp [refForm,zero]⟩
    · obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card (card.trans_lt lt)
      exact ⟨some j,by simpa using nj,(mem_filter.mp hj).2⟩
  let b := fun i => decide (c i = refForm r c)
  let w : Region m k := ⟨(A,r,b),card,hr⟩
  have vanish : constraints X w (y-lsrFit X p) = 0 := by
    ext i
    rw [constraintRow,Pi.zero_apply]
    split
    · rename_i hi
      have ab : |c i| = C := (mem_filter.mp (sub hi)).2
      change c i - signCube b i * refForm r c = 0
      rcases abs_eq_abs.mp (ab.trans absr.symm) with e|e
      · simp [signCube,b,e]
      · by_cases eq : c i = refForm r c
        · simp [signCube,b,eq]
        · rw [show signCube b i = -1 by simp [signCube,b,eq],e];ring
    · rfl
  rw [map_sub,sub_eq_zero] at vanish
  refine ⟨w,systemInjective hx pc w ?_⟩
  rw [solves]
  ext i
  rw [systemRow]
  split
  · rw [vanish]
  · rename_i hi
    have z : p i = 0 := by
      by_contra nz
      exact hi (ha (mem_filter.mpr ⟨mem_univ _,nz⟩))
    rw [constraintRow,ite_eq_right hi,z]

theorem solveDiag (hx : lsrDesign X) (pc : lsrPC X) (w : Region m k) (j : Fin m) :
    solveRegion hx pc w (X j) j = if j ∈ w.val.1 then 1 else 0 := by
  by_cases hj : j ∈ w.val.1
  · have col : lsrFit X (lsrBasis m j) = X j := by
      ext i; simp [lsrFit,lsrMix,lsrBasis]
    have same : solveRegion hx pc w (X j) = lsrBasis m j := by
      apply systemInjective hx pc w
      rw [solves]
      ext i
      rw [systemRow,col]
      split
      · rfl
      · rename_i hi
        rw [constraintRow,ite_eq_right hi,lsrBasis,ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [same,lsrBasis,ite_eq_left rfl,ite_eq_left hj]
  · have h := congrFun (solves hx pc w (X j)) j
    rw [systemRow,ite_eq_right hj,constraintRow,ite_eq_right hj] at h
    rwa [ite_eq_right hj]

abbrev Endo (n : ℕ) := lsrV n →ₗ[ℝ] lsrV n
noncomputable def diag (L : Endo n) := ∑ i, L (lsrBasis n i) i

theorem traceRegion (hx : lsrDesign X) (pc : lsrPC X) (w : Region m k) :
    diag ((lrLinear X).comp (solveRegion hx pc w)) = k := by
  let N := solveRegion hx pc w
  change ∑ i, ∑ j, N (lsrBasis n i) j * X j i = _
  rw [sum_comm]
  calc
    _ = ∑ j, N (X j) j := by
      apply sum_congr rfl
      intro j _
      have vec : ∑ i, X j i • lsrBasis n i = X j := by ext; simp [lsrBasis]
      have eq := congrArg (fun v => N v j) vec
      simp only [map_sum,map_smul] at eq
      rw [Finset.sum_apply] at eq
      exact (sum_congr rfl (fun i _ => mul_comm _ _)).trans eq
    _ = _ := by simp [N,solveDiag,←sum_filter,w.property.1]

open MeasureTheory ProbabilityTheory

def diffuse (μ : Measure (lsrV n)) :=
  ∀ {p q : lsrV n →ₗ[ℝ] ℝ}, (∃ v, p v ≠ q v) → ∀ᵐ y ∂μ, p y ≠ q y

-- The given multivariate MGF determines the law of every nonzero linear form.
-- Each such law is a real Gaussian of strictly positive variance.
theorem diffuseGaussian {μ : Measure (lsrV n)} {u : lsrV n} {v : ℝ}
    (hm : lsrModel μ u v) (hg : lsrGaussian μ u v) : diffuse μ := by
  haveI : IsProbabilityMeasure μ := hm.1
  intro p q ne
  let L := p-q
  let r : lsrV n := fun j => L (lsrBasis n j)
  have rep (y : lsrV n) : L y = lsrDot r y := by
    have e : ∑ i, y i • lsrBasis n i = y := by ext; simp [lsrBasis]
    have h := congrArg L e
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  have pos : 0 < v * lsrLoss r := by
    apply mul_pos hm.2.1
    apply lt_of_le_of_ne (lsrZero _)
    intro eq
    have zr := lsrLossZero _ eq.symm
    obtain ⟨z,nz⟩ := ne
    have h := rep z
    rw [zr] at h
    exact nz (sub_eq_zero.mp (by simpa [L,lsrDot] using h))
  let w : NNReal := ⟨_,pos.le⟩
  have expEq (a : ℝ) : (fun y => Real.exp (a * L y)) =
      fun y => Real.exp (lsrDot (lsrScale a r) y) := by
    funext y
    rw [rep,lsrDotScale]
  have law : mgf L μ = mgf id (gaussianReal (lsrDot r u) w) := by
    rw [mgf_id_gaussianReal]
    funext t
    rw [mgf,expEq,(hg _).2,lsrDotScale,lsrScaleLoss]
    change Real.exp _ = Real.exp (lsrDot r u * t + (v*lsrLoss r)*t^2/2)
    congr 1
    ring
  have domain : integrableExpSet L μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun y => Real.exp (t * L y)) μ
    rw [expEq]
    exact (hg _).1
  have hmap := Measure.ext_of_complexMGF_eq L.continuous_of_finiteDimensional.aemeasurable
    (measurable_id.aemeasurable (μ := gaussianReal (lsrDot r u) w))
    (funext fun z => eqOn_complexMGF_of_mgf law (x := z) (by simp [domain]))
  rw [Measure.map_id] at hmap
  have hz : (μ.map L) {0} = 0 := by
    rw [hmap]
    exact gaussianReal_absolutelyContinuous _ (show w ≠ 0 from
      (show 0 < w from pos).ne') (measure_singleton _)
  rw [Measure.map_apply L.continuous_of_finiteDimensional.measurable (measurableSet_singleton _)] at hz
  rw [ae_iff]
  convert hz using 2
  ext z
  simp [L,sub_eq_zero]

variable {μ : Measure (lsrV n)} {f : lsrV n → lsrV n}

theorem branchDistinct (nice : diffuse μ) (L M : Endo n) :
    ∀ᵐ y ∂μ, L y = M y → L=M := by
  by_cases eq : L=M
  · exact Eventually.of_forall (fun _ _ => eq)
  obtain ⟨x,i,ne⟩ : ∃ x i, L x i ≠ M x i := by
    by_contra! h
    exact eq (LinearMap.ext (fun x => funext (h x)))
  have h := nice (p := (LinearMap.proj i).comp L) (q := (LinearMap.proj i).comp M) ⟨x,ne⟩
  filter_upwards [h] with y hy
  exact fun he => (hy (congrFun he i)).elim

def regularAE (μ : Measure (lsrV n)) (f : lsrV n → lsrV n) (k : ℕ) :=
  ∀ᵐ y ∂μ, ∃ L : Endo n, diag L = k ∧ ∀ᶠ z in 𝓝 y, f z = L z

theorem finiteLinear {ι : Type} [Finite ι] (nice : diffuse μ)
    (B : ι → Endo n) (tr : ∀ i, diag (B i) = k)
    (forms : ∀ y, ∃ i, f y = B i y) (cont : Continuous f) : regularAE μ f k := by
  have distinct : ∀ᵐ y ∂μ, ∀ i j, B i y = B j y → B i = B j :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => branchDistinct nice _ _)
  filter_upwards [distinct] with y hd
  obtain ⟨i,eq⟩ := forms y
  have stable : ∀ᶠ z in 𝓝 y, ∀ j, f z = B j z → B i = B j := by
    refine eventually_all.mpr fun j => ?_
    by_cases same : B i = B j
    · exact Eventually.of_forall (fun _ _ => same)
    have ne : f y - B j y ≠ 0 := fun h => same (hd i j (eq.symm.trans (sub_eq_zero.mp h)))
    have ev := (cont.sub (B j).continuous_of_finiteDimensional).continuousAt.eventually_ne ne
    exact ev.mono (fun _ hz he => (hz (sub_eq_zero.mpr he)).elim)
  refine ⟨B i,tr i,?_⟩
  filter_upwards [stable] with z hz
  obtain ⟨j,hj⟩ := forms z
  rw [hz j hj,hj]

theorem regularMode (hx : lsrDesign X) (pc : lsrPC X) (nice : diffuse μ) (hk : k ≤ m)
    {mode : lsrMode} (hf : lsrEstimatorMode X mode k f) :
    regularAE μ f k ∧ ∃ K, LipschitzWith K f := by
  have data (y) : ∃ p C, f y = lsrFit X p ∧ fitsAt k p (lsrCorr X (y-lsrFit X p)) C := by
    obtain ⟨R,run,l,hl,eq⟩ := hf y
    change l = lsrCut R k at hl
    subst l
    obtain ⟨C,cert⟩ := atCut pc (ordinaryOf hx pc run) k
    exact ⟨_,C,eq,cert⟩
  obtain ⟨K,lip⟩ := fitLip hx pc data
  refine ⟨finiteLinear nice (fun w : Region m k => (lrLinear X).comp (solveRegion hx pc w))
    (traceRegion hx pc) ?_ lip.continuous,K,lip⟩
  intro y
  obtain ⟨p,C,eq,cert⟩ := data y
  obtain ⟨w,he⟩ := fitsRegion hx pc hk cert
  exact ⟨w,by rw [LinearMap.comp_apply,he,eq];rfl⟩

-- Multivariate uniqueness follows by applying the scalar MGF theorem on
-- each continuous linear functional, then using characteristic functions.
theorem expLaw {ν : Measure (lsrV n)} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ r, 0 < (∫ y, Real.exp (lsrDot r y) ∂μ) ∧
      (∫ y, Real.exp (lsrDot r y) ∂μ) = ∫ y, Real.exp (lsrDot r y) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  ext1 L
  let r : lsrV n := fun j => L (lsrBasis n j)
  have rep (y : lsrV n) : L y = lsrDot r y := by
    have e : ∑ i, y i • lsrBasis n i = y := by ext; simp [lsrBasis]
    have b := congrArg L e
    simp only [map_sum,map_smul,smul_eq_mul] at b
    exact b.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  have form (a : ℝ) (y : lsrV n) : a * L y = lsrDot (lsrScale a r) y := by rw [rep,lsrDotScale]
  have laws : mgf L μ = mgf L ν := by
    ext a
    simp only [mgf,form]
    exact (h _).2
  have all : integrableExpSet L μ = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    apply mgf_pos_iff.mp
    simp only [mgf,form]
    exact (h _).1
  have eq := Measure.ext_of_complexMGF_eq L.continuous.aemeasurable
    L.continuous.aemeasurable (funext fun z => eqOn_complexMGF_of_mgf laws
      (x:=z) (by simp [all]))
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,eq]

variable {center : lsrV n} {var : ℝ}

noncomputable def slide (var : ℝ) (i : Fin n) (t : ℝ) (y : lsrV n) :=
  y + (t*var) • lsrBasis n i

theorem dotPlus (p q r : lsrV n) : lsrDot (p+q) r = lsrDot p r + lsrDot q r := by
  simp [lsrDot,add_mul,sum_add_distrib]

theorem normPlus (p q : lsrV n) :
    lsrLoss (p+q) = lsrLoss p + 2*lsrDot p q + lsrLoss q := by
  unfold lsrLoss
  rw [dotPlus,lsrDotComm p,dotPlus,lsrDotComm q (p+q),dotPlus,lsrDotComm q p]
  ring

theorem coordinateMGF (hg : lsrGaussian μ center var) (i : Fin n) (t : ℝ) :
    Integrable (fun y => Real.exp (t*y i)) μ ∧
      (∫ y, Real.exp (t*y i) ∂μ) = Real.exp (t*center i + var*t^2/2) := by
  have eq : lsrLoss (lsrBasis n i) = 1 := by simp [lsrLoss,lsrBasisDot,lsrBasis]
  simpa only [lsrDotScale,lsrBasisDot,lsrScaleLoss,eq,mul_one] using
    hg (lsrScale t (lsrBasis n i))

theorem tiltedNormal (hm : lsrModel μ center var) (hg : lsrGaussian μ center var)
    (i : Fin n) (t : ℝ) :
    μ.tilted (fun y => t*y i) = μ.map (slide var i t) := by
  haveI : IsProbabilityMeasure μ := hm.1
  have h := coordinateMGF hg i t
  haveI : IsProbabilityMeasure (μ.tilted (fun y => t*y i)) := isProbabilityMeasure_tilted h.1
  have shift : Continuous (slide var i t) := by unfold slide;fun_prop
  apply expLaw
  intro r
  let p := lsrScale t (lsrBasis n i)
  have linear : (fun y : lsrV n => t*y i) + lsrDot r = lsrDot (p+r) := by
    ext y;rw [dotPlus];simp only [p,Pi.add_apply,lsrDotScale,lsrBasisDot]
  rw [integral_exp_tilted,linear,(hg _).2,h.2]
  refine ⟨by positivity,?_⟩
  rw [integral_map shift.aemeasurable (by apply Continuous.aestronglyMeasurable;unfold lsrDot;fun_prop)]
  have form (y) : Real.exp (lsrDot r (slide var i t y)) =
      Real.exp (t*var*r i) * Real.exp (lsrDot r y) := by
    change Real.exp (lsrDot r (y + lsrScale (t*var) (lsrBasis n i))) = _
    rw [lsrDotComm,dotPlus,lsrDotComm y,lsrDotScale,lsrBasisDot,←Real.exp_add,add_comm]
  simp_rw [form]
  rw [integral_const_mul,(hg _).2,←Real.exp_add,←Real.exp_sub,dotPlus,normPlus]
  have unit : lsrLoss (lsrBasis n i) = 1 := by simp [lsrLoss,lsrBasisDot,lsrBasis]
  unfold p
  rw [lsrDotScale,lsrBasisDot,lsrDotScale,lsrBasisDot,lsrScaleLoss,unit]
  congr 1
  ring

theorem expNormInt (hg : lsrGaussian μ center var) (i : Fin n) (r : ℝ) :
    Integrable (fun y => Real.exp (r*‖y‖)) μ := by
  let g := fun j : Fin n => fun y : lsrV n => Real.exp (r*y j) + Real.exp ((-r)*y j)
  have h (j : Fin n) : Integrable (g j) μ :=
    (coordinateMGF hg j r).1.add (coordinateMGF hg j (-r)).1
  apply (integrable_finsetSum univ (fun j _ => h j)).mono'
    (by apply Continuous.aestronglyMeasurable; fun_prop)
  apply Eventually.of_forall
  intro y
  obtain ⟨j,s,hs,eq⟩ := peakExists y (by exact Nat.zero_lt_of_lt i.isLt)
  have pos (j) (_ : j ∈ (univ : Finset (Fin n))) : 0 ≤ g j y :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  apply le_trans _ (single_le_sum pos (mem_univ j))
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←eq]
  unfold g
  rcases (abs_eq one_pos.le).mp hs with rfl|rfl
  · rw [one_mul];exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [neg_one_mul,mul_neg,←neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

variable {g : lsrV n → ℝ} {K : NNReal}

theorem lipGrowth (lip : LipschitzWith K g) (y : lsrV n) :
    |g y| ≤ (|g 0| + (K:ℝ)) * Real.exp ‖y‖ := by
  have h := (lipschitzWith_iff_norm_sub_le.mp lip) y 0
  rw [sub_zero,Real.norm_eq_abs] at h
  have u : 1 ≤ Real.exp ‖y‖ := Real.one_le_exp (norm_nonneg _)
  have v : ‖y‖ ≤ Real.exp ‖y‖ := by linarith [Real.add_one_le_exp ‖y‖]
  have hx := abs_sub_abs_le_abs_sub (g y) (g 0)
  rw [add_mul]
  exact le_trans (by linarith : |g y| ≤ |g 0| + K*‖y‖)
    (add_le_add (le_mul_of_one_le_right (abs_nonneg _) u)
      (mul_le_mul_of_nonneg_left v K.coe_nonneg))

theorem lipInt (hg : lsrGaussian μ center var) (i : Fin n) (lip : LipschitzWith K g) :
    Integrable g μ := by
  apply ((expNormInt hg i 1).const_mul (|g 0| + (K:ℝ))).mono' lip.continuous.aestronglyMeasurable
  exact Eventually.of_forall fun y => by simpa using lipGrowth lip y

theorem weightedDerivative (hg : lsrGaussian μ center var) (i : Fin n)
    (lip : LipschitzWith K g) :
    Integrable (fun y => g y * y i) μ ∧
    HasDerivAt (fun t : ℝ => ∫ y, g y * Real.exp (t*y i) ∂μ)
      (∫ y, g y * y i ∂μ) 0 := by
  let B := |g 0| + (K:ℝ)
  let F := fun (t : ℝ) (y : lsrV n) => g y * Real.exp (t*y i)
  let H := fun (t : ℝ) (y : lsrV n) => g y * (Real.exp (t*y i) * y i)
  have meas (t) : AEStronglyMeasurable (F t) μ := by
    apply Continuous.aestronglyMeasurable
    exact lip.continuous.mul (by fun_prop)
  have hm : AEStronglyMeasurable (H 0) μ := by
    apply Continuous.aestronglyMeasurable
    exact lip.continuous.mul (by fun_prop)
  have diff (y) (t : ℝ) : HasDerivAt (fun z => F z y) (H t y) t := by
    simpa [F,H] using ((((hasDerivAt_id' t).mul_const (y i)).exp).const_mul (g y))
  have bound (y) (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) : ‖H t y‖ ≤ B * Real.exp (3*‖y‖) := by
    have small : |t| ≤ 1 := (abs_lt.mpr ht).le
    have prod : t*y i ≤ ‖y‖ := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) small).trans (componentBound _ _)
    have cap : |y i| ≤ Real.exp ‖y‖ :=
      (componentBound _ _).trans (by linarith [Real.add_one_le_exp ‖y‖])
    unfold H
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (B * Real.exp ‖y‖) * (Real.exp ‖y‖ * Real.exp ‖y‖) := by
        apply mul_le_mul (lipGrowth lip y) _ (by positivity) (by positivity)
        exact mul_le_mul (Real.exp_le_exp.mpr prod) cap (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc,←Real.exp_add,←Real.exp_add];ring_nf
  have int : Integrable (F 0) μ := by simpa [F] using lipInt hg i lip
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := H) (Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) one_pos)
    (Eventually.of_forall meas) int hm (Eventually.of_forall bound)
    ((expNormInt hg i 3).const_mul B) (Eventually.of_forall fun y t _ => diff y t)
  simpa [H,F] using result

noncomputable def gain (g : lsrV n → ℝ) (v : ℝ) (i : Fin n) (y : lsrV n) :=
  lineDeriv ℝ g y (v • lsrBasis n i)

theorem axisLip (lip : LipschitzWith K f) (i : Fin n) :
    LipschitzWith K (fun y => f y i) :=
  lipschitzWith_iff_norm_sub_le.mpr (fun y z => (norm_le_pi_norm (f y-f z) i).trans
    ((lipschitzWith_iff_norm_sub_le.mp lip) y z))

theorem slideAt {L : Endo n} (fit : ∀ᶠ z in 𝓝 y, f z = L z)
    (v : ℝ) (i : Fin n) :
    HasDerivAt (fun t => f (slide v i t y) i) (v * L (lsrBasis n i) i) 0 ∧
    gain (fun z => f z i) v i y = v * L (lsrBasis n i) i := by
  have cont : Continuous (fun t => slide v i t y) := by unfold slide; fun_prop
  have ht : Tendsto (fun t => slide v i t y) (𝓝 0) (𝓝 y) := by
    simpa [slide] using cont.tendsto 0
  have he : (fun t => f (slide v i t y) i) =ᶠ[𝓝 0]
      (fun t => L y i + t * (v * L (lsrBasis n i) i)) := by
    filter_upwards [ht.eventually fit] with t he
    rw [he]
    change L (y+(t*v) • lsrBasis n i) i = _
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have h : HasDerivAt (fun t => f (slide v i t y) i) (v * L (lsrBasis n i) i) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (v * L (lsrBasis n i) i)).const_add (L y i))
  refine ⟨h,?_⟩
  unfold gain lineDeriv
  simp only [smul_smul,smul_eq_mul]
  exact h.deriv

theorem slideDerivative (hm : lsrModel μ center var) (hg : lsrGaussian μ center var)
    (i : Fin n) (lip : LipschitzWith K f) (reg : regularAE μ f k) :
    Integrable (gain (fun z => f z i) var i) μ ∧
    HasDerivAt (fun t : ℝ => ∫ y, f (slide var i t y) i ∂μ)
      (∫ y, gain (fun z => f z i) var i y ∂μ) 0 := by
  haveI : IsProbabilityMeasure μ := hm.1
  let g := fun z => f z i
  let r := var • lsrBasis n i
  let F := fun t y => g (slide var i t y)
  let B := (K:ℝ) * ‖r‖
  have h := axisLip lip i
  have hm' (t) : AEStronglyMeasurable (F t) μ :=
    (h.continuous.comp (show Continuous (slide var i t) by unfold slide;fun_prop)).aestronglyMeasurable
  have h0 : Integrable (F 0) μ := by simpa [F,g,slide] using lipInt hg i h
  have meas : Measurable (gain g var i) := measurable_lineDeriv (𝕜 := ℝ) (v := r) h.continuous
  have hl (y) : LipschitzOnWith (Real.nnabs B) (fun t => F t y) Set.univ := by
    have he : (fun t => F t y) = g ∘ (fun t : ℝ => y+t • r) := by
      ext t
      simp [F,r,slide,smul_smul]
    have lin : LipschitzWith ‖r‖₊ (fun t : ℝ => y+t • r) := by
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro t s
      rw [add_sub_add_left_eq_sub,←sub_smul,norm_smul,mul_comm]
      exact le_rfl
    have e : Real.nnabs B = K * ‖r‖₊ := by
      apply NNReal.eq
      change |B| = ↑K * ‖r‖
      exact abs_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))
    rw [he,e]
    exact (h.comp lin).lipschitzOnWith
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F:=F) (bound:=fun _ => B)
    (s:=Set.univ) univ_mem (Eventually.of_forall hm') h0 meas.aestronglyMeasurable
    (Eventually.of_forall hl) (integrable_const _) ?_
  filter_upwards [reg] with y hy
  obtain ⟨L,_,fit⟩ := hy
  obtain ⟨hd,he⟩ := slideAt fit var i
  exact he.symm ▸ hd

theorem tiltIdentity (hm : lsrModel μ center var) (hg : lsrGaussian μ center var)
    (i : Fin n) (cont : Continuous g) (t : ℝ) :
    (∫ y, g y * Real.exp (t*y i) ∂μ) =
      Real.exp (t*center i + var*t^2/2) * (∫ y, g (slide var i t y) ∂μ) := by
  have shift : Continuous (slide var i t) := by unfold slide;fun_prop
  rw [←integral_map shift.aemeasurable cont.aestronglyMeasurable,←tiltedNormal hm hg,
    integral_tilted,(coordinateMGF hg i t).2,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [smul_eq_mul]
  field_simp

-- Differentiate the same expectation as an exponential tilt and as a
-- translation. This proves the needed Gaussian integration-by-parts formula.
theorem steinOne (hm : lsrModel μ center var) (hg : lsrGaussian μ center var)
    (i : Fin n) (lip : LipschitzWith K f) (reg : regularAE μ f k) :
    Integrable (gain (fun z => f z i) var i) μ ∧
    (∫ y, f y i * (y i-center i) ∂μ) = ∫ y, gain (fun z => f z i) var i y ∂μ := by
  obtain ⟨int,d⟩ := slideDerivative hm hg i lip reg
  have g := axisLip lip i
  obtain ⟨ig,dg⟩ := weightedDerivative hg i g
  have ep : HasDerivAt (fun t : ℝ => Real.exp (t*center i + var*t^2/2)) (center i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (center i)).add
      ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul var).div_const 2)).exp
  have he := (ep.mul d).congr_of_eventuallyEq (Eventually.of_forall (tiltIdentity hm hg i g.continuous))
  have eq := dg.unique he
  simp only [zero_mul,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div,add_zero,Real.exp_zero,
    one_mul,slide,zero_smul] at eq
  refine ⟨int,?_⟩
  simp_rw [mul_sub]
  rw [integral_sub ig ((lipInt hg i g).mul_const _),integral_mul_const,eq]
  ring

theorem normalDF (hm : lsrModel μ center var) (hg : lsrGaussian μ center var)
    (lip : LipschitzWith K f) (reg : regularAE μ f k) : lsrDf μ center var f = k := by
  haveI : IsProbabilityMeasure μ := hm.1
  let h := fun (i : Fin n) y => gain (fun z => f z i) var i y
  have pointwise : (fun y => ∑ i, h i y) =ᵐ[μ] fun _ => var * k := by
    filter_upwards [reg] with y hy
    obtain ⟨L,tr,fit⟩ := hy
    change ∑ i, h i y = var * k
    rw [←tr,diag,mul_sum]
    exact sum_congr rfl fun i _ => (slideAt fit var i).2
  unfold lsrDf
  rw [sum_congr rfl (fun i _ => (steinOne hm hg i lip reg).2)]
  rw [←integral_finsetSum (f := h) _ (fun i _ => (steinOne hm hg i lip reg).1),
    integral_congr_ae pointwise,integral_const,probReal_univ,one_smul]
  exact mul_div_cancel_left₀ _ hm.2.1.ne'

theorem prove_claim_64 : Audit.A3271.claim_64 := by
  intro n m X hx pc
  constructor
  · intro y P Q R _ hp hq hr
    exact ⟨sameModes hx pc hp hq,sameModes hx pc hp hr⟩
  · intro μ center var hm hg k hk f mode hf
    obtain ⟨reg,K,lip⟩ := regularMode hx pc (diffuseGaussian hm hg) hk hf
    exact normalDF hm hg lip reg

end Sub.S7758
