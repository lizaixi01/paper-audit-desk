import Mathlib
import Audit.A3271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7742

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
  exact ⟨_,T.lipschitz.comp (H.lipschitz.comp (R.lipschitz.sub cont))⟩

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
    lsrSupport (P.b k) ⊆ P.A k

theorem advance (pc : lsrPC X) (run : lsrRun lsrMode.ordinary X y P)
    (hk : k < P.L) (old : compatible X y P k) :
    compatible X y P (k+1) ∧ P.A k ⊆ P.A (k+1) ∧ lsrSupport (P.b (k+1)) ⊆ P.A k := by
  let c := lsrCC X y P k
  let e := lsrCC X y P (k+1)
  let A := P.A k
  let g := P.g k
  let t := P.t k
  let D := P.C k - t*lsrGauge A g
  obtain ⟨atK,same,next,jump⟩ := (lsrCleanOfRun run (by decide)
    (fun i hi => (run.1.2.2 i hi).1.2.2.2.2)).2.2 k hk
  obtain ⟨ht,_,_,_,branch⟩ := (run.1.2.2 k hk).2
  obtain ⟨M,sup,active⟩ := (branch.resolve_right (by simp)).2.2
  obtain ⟨C,hC,signs,supp⟩ := old
  have hc : lsrInitial c (P.C k) A := atK.1
  have hf : lsrFace (lsrFlip X (lsrSigns c)) A g := atK.2
  rw [lsrSupUnique hC hc.2.1] at signs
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
  refine ⟨⟨D,hs,?_,inside.trans monotone⟩,monotone,inside⟩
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
    obtain ⟨M,hM,_⟩ := run.1.2.1
    refine ⟨M,hM,?_,?_⟩
    · simp [run.1.1]
    · simp [run.1.1,lsrSupport]
  | succ k ih => exact (advance pc run hk (ih (Nat.le_of_succ_le hk))).1

theorem nested (pc : lsrPC X) (run : lsrRun lsrMode.ordinary X y P)
    {i j : ℕ} (le : i ≤ j) (hj : j ≤ P.L) : P.A i ⊆ P.A j := by
  induction j, le using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih =>
    have lt : j < P.L := hj
    exact (ih lt.le).trans (advance pc run lt (trackGood pc run lt.le)).2.1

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
      have step := advance pc run (hi.trans_le le) (trackGood pc run (hi.trans_le le).le)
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

theorem estimatorLip (hx : lsrDesign X) (pc : lsrPC X)
    {f : lsrV n → lsrV n} (hf : lsrEstimator X k f) : ∃ K, LipschitzWith K f := by
  apply fitLip (k := k) hx pc
  intro z
  obtain ⟨p,run,l,hl,eq⟩ := hf z
  change l = lsrCut p k at hl
  subst l
  obtain ⟨C,cert⟩ := atCut pc run k
  exact ⟨p.b (lsrCut p k),C,eq,cert⟩

theorem aclOfLip {g : lsrV n → ℝ} {K : NNReal} (lip : LipschitzWith K g) : lsrAcl g := by
  intro i
  let v := lsrBasis n i
  constructor
  · apply Eventually.of_forall
    intro y a b
    have cf : ContDiff ℝ 1 (fun t : ℝ => y + t • v) := by fun_prop
    exact lip.comp_absolutelyContinuousOnInterval
      (cf.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := b))
  · have hm : Measurable (lsrDiag g i) :=
      measurable_lineDeriv (𝕜 := ℝ) (v := v) lip.continuous
    apply (locallyIntegrable_const ((K:ℝ)*‖v‖)).mono hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    exact le_trans (norm_lineDeriv_le_of_lipschitz ℝ (v := v) (x₀ := y) lip) (le_abs_self _)

theorem prove_claim_7 : Audit.A3271.claim_7 := by
  intro n m X hx pc k _ f hf
  obtain ⟨K,lip⟩ := estimatorLip hx pc hf
  refine ⟨lip.continuous,fun i => aclOfLip (K := K) ?_⟩
  rw [lipschitzWith_iff_norm_sub_le]
  intro y z
  exact (norm_le_pi_norm (f y-f z) i).trans ((lipschitzWith_iff_norm_sub_le.mp lip) y z)

-- In particular the same global bound covers both sides of a double entry
-- and the boundary where one of the fitted values is repeated.
theorem prove_claim_21 : Audit.A3271.claim_21 := by
  intro n m X P hx field pc k y i j _
  have est : lsrEstimator X (k+1) (lsrEst X P (k+1)) :=
    fun z => ⟨P z,field z,lsrCut (P z) (k+1),rfl,rfl⟩
  obtain ⟨K,lip⟩ := estimatorLip hx pc est
  apply Eventually.of_forall
  intro z
  refine ⟨lip.continuous.continuousAt,↑K+1,by positivity,?_⟩
  apply Eventually.of_forall
  intro w
  exact ((lipschitzWith_iff_norm_sub_le.mp lip) w z).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end Sub.S7742
