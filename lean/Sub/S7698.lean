import Mathlib
import Audit.A3271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7698

open Audit.A3271 Finset Filter Topology
open scoped Classical
variable {n m : ℕ} {X : LX n m} {y : LV n} {b : ℝ → LV m} {a t u v C D : ℝ}

-- Distance comparison for two trajectories. Right-hand derivatives suffice.
theorem rightDesc {f : ℝ → ℝ} {r z U : ℝ}
    (h : HasDerivWithinAt f r (Set.Ici z) z) (hr : r < 0) (hz : z < U) :
    ∃ t ∈ Set.Ioo z U, f t < f z := by
  have eq : Set.Ici z \ {z} = Set.Ioi z := by ext t; simp [lt_iff_le_and_ne,ne_comm]
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp h
  rw [eq] at hd
  have h1 : ∀ᶠ t in 𝓝[>] z, z < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ t in 𝓝[>] z, t < U := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hz)
  obtain ⟨t,ht,hl,hu⟩ := ((hd.eventually (gt_mem_nhds hr)).and (h1.and h2)).exists
  have gap : 0 < t-z := sub_pos.mpr hl
  rw [slope_def_field,div_lt_iff₀ gap,zero_mul] at ht
  exact ⟨t,⟨hl,hu⟩,sub_neg.mp ht⟩

noncomputable def separation (X : lsrX n m) (p q : lsrV m) :=
  lsrLoss (lsrFit X p - lsrFit X q)

theorem sepSwap (X : lsrX n m) (p q : lsrV m) :
    separation X p q = separation X q p := by
  unfold separation lsrLoss lsrDot
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

theorem sepCont {α : Type} [TopologicalSpace α] {E : Set α} {p q : α → lsrV m}
    (X : lsrX n m) (hp : ContinuousOn p E) (hq : ContinuousOn q E) :
    ContinuousOn (fun z => separation X (p z) (q z)) E := by
  have h : Continuous (lsrFit X) := by unfold lsrFit lsrMix; fun_prop
  have h' : Continuous (lsrLoss (n := n)) := by unfold lsrLoss lsrDot; fun_prop
  exact h'.comp_continuousOn ((h.comp_continuousOn hp).sub (h.comp_continuousOn hq))

theorem fitDerv {p : ℝ → lsrV m} {v : lsrV m} {z : ℝ}
    (X : lsrX n m) (hp : HasDerivWithinAt p v (Set.Ici z) z) :
    HasDerivWithinAt (fun t => lsrFit X (p t)) (lsrFit X v) (Set.Ici z) z := by
  rw [hasDerivWithinAt_pi] at hp ⊢
  intro i
  exact HasDerivWithinAt.fun_sum (u := univ) (fun j _ => (hp j).mul_const (X j i))

theorem sepDerv {p : ℝ → lsrV m} {v : lsrV m} {z : ℝ} (X : lsrX n m) (q : lsrV m)
    (hp : HasDerivWithinAt p v (Set.Ici z) z) :
    HasDerivWithinAt (fun t => separation X (p t) q)
      (2 * lsrDot (lsrFit X v) (lsrFit X (p z) - lsrFit X q)) (Set.Ici z) z := by
  have h := (fitDerv X hp).sub_const (lsrFit X q)
  have hc := hasDerivWithinAt_pi.mp h
  have hh := HasDerivWithinAt.fun_sum (u := univ) (fun i _ => (hc i).mul (hc i))
  unfold lsrDot
  rw [mul_sum]
  convert hh using 1
  · rfl
  apply sum_congr rfl
  intro j _
  ring

theorem sigAbs (x : ℝ) : |lsrSign x| ≤ 1 := by
  unfold lsrSign
  split_ifs <;> norm_num

theorem sigDot (x : ℝ) : lsrSign x * x = |x| := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [lsrSign,h,abs_of_neg h]
  · simp [h]
  · simp [lsrSign,h,not_lt.mpr h.le,abs_of_pos h]

theorem signedBound (x s : ℝ) (h : |s| ≤ 1) : s * x ≤ |x| := by
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

-- The fitted tangent, normalized as in (3.10), attains the maximum residual
-- correlation over every signed column. Compare it at a second residual.
theorem veloBound {r s : lsrV n} {A : lsrA m} {v : lsrV n}
    (hc : lsrInitial (lsrCorr X r) C A)
    (simple : lsrSimplex (lsrFlip X (lsrSigns (lsrCorr X r))) A v)
    (bound : ∀ j, |lsrCorr X s j| ≤ D) :
    lsrDot v (s-r) ≤ D-C := by
  obtain ⟨p,nn,hs,rfl⟩ := simple
  have hi (j) (hj : j ∈ A) : |lsrCorr X r j| = C := by
    rw [hc.2.2] at hj
    exact (mem_filter.mp hj).2
  rw [lsrDotMix]
  calc
    _ ≤ ∑ j ∈ A, p j * (D-C) := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (nn j hj)
      rw [lsrDotSub,lsrFlip,lsrDotScale,lsrDotScale]
      change lsrSign (lsrCorr X r j) * lsrCorr X s j -
        lsrSign (lsrCorr X r j) * lsrCorr X r j ≤ D-C
      rw [sigDot,hi j hj]
      exact sub_le_sub ((signedBound _ _ (sigAbs _)).trans (bound j)) le_rfl
    _ = _ := by rw [←sum_mul,hs,one_mul]

theorem compareAt {p q v : lsrV m} {A : lsrA m}
    (hc : lsrInitial (lsrCorr X (y-lsrFit X p)) C A)
    (simple : lsrSimplex (lsrFlip X (lsrSigns (lsrCorr X (y-lsrFit X p)))) A
      (lsrScale a (lsrFit X v)))
    (bound : ∀ j, |lsrCorr X (y-lsrFit X q) j| ≤ D) :
    a * lsrDot (lsrFit X v) (lsrFit X p - lsrFit X q) ≤ D-C := by
  have h := veloBound hc simple bound
  rw [show y-lsrFit X q-(y-lsrFit X p) = lsrFit X p-lsrFit X q by abel,lsrDotScale] at h
  exact h

-- At a closest point of the second path, its right derivative points away
-- from the first point. The maximum correlation there is at most C.
theorem closestCorr {P Q : ℝ → lsrV m} {t z Z : ℝ} {A : lsrA m}
    (hc : lsrInitial (lsrCorr X (y-lsrFit X (P t))) C A)
    (hq : lsrIdeal X y Z Q) (hz : z ∈ Set.Icc 0 Z)
    (best : IsMinOn (fun s => separation X (P t) (Q s)) (Set.Icc 0 Z) z) :
    ∀ j, |lsrCorr X (y-lsrFit X (Q z)) j| ≤ C := by
  rcases lt_or_eq_of_le hz.2 with lt | rfl
  · obtain ⟨D,B,w,r,hd,dw,hr,hw⟩ := hq.2.2.2.2 z ⟨hz.1,lt⟩
    have dn : 0 ≤ 2 * lsrDot (lsrFit X w) (lsrFit X (Q z) - lsrFit X (P t)) := by
      by_contra! neg
      obtain ⟨s,hs,de⟩ := rightDesc (sepDerv X (P t) dw) neg lt
      rw [sepSwap X _ (P t),sepSwap X _ (P t)] at de
      exact (best (show s ∈ Set.Icc 0 Z from ⟨hz.1.trans hs.1.le,hs.2.le⟩)).not_gt de
    have hd' := compareAt hd hw.1 hc.2.1.1
    have cmp : D ≤ C := by
      apply sub_nonneg.mp
      exact (mul_nonneg hr.le (by linarith)).trans hd'
    exact fun j => (hd.2.1.1 j).trans cmp
  · intro j
    rw [hq.2.2.1 j,abs_zero]
    exact hc.1.le

-- For any positive ε, maximize x subject to separation ≤ ε x. If x has not
-- reached the desired time T, moving forward while holding a closest point
-- fixed decreases separation - ε x, contradicting maximality.
theorem barrier {P Q : ℝ → lsrV m} {T U Z ε : ℝ}
    (hp : lsrIdeal X y U P) (hq : lsrIdeal X y Z Q) (hT : T ∈ Set.Icc 0 U)
    (he : 0 < ε) : ∃ z ∈ Set.Icc 0 Z, separation X (P T) (Q z) ≤ ε*T := by
  let R := Set.Icc (0:ℝ) T ×ˢ Set.Icc (0:ℝ) Z
  let S := {p : ℝ × ℝ | p ∈ R ∧ separation X (P p.1) (Q p.2) ≤ ε*p.1}
  have h1 : ContinuousOn (fun p : ℝ × ℝ => P p.1) R :=
    hp.2.2.2.1.comp continuous_fst.continuousOn (fun _ h => ⟨h.1.1,h.1.2.trans hT.2⟩)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => Q p.2) R :=
    hq.2.2.2.1.comp continuous_snd.continuousOn (fun _ h => h.2)
  have cr : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have cs : IsCompact S := cr.of_isClosed_subset
    (cr.isClosed.isClosed_le (sepCont X h1 h2)
      (continuous_const.mul continuous_fst).continuousOn) (fun _ h => h.1)
  have ini : (0,0) ∈ S := by
    refine ⟨⟨⟨le_rfl,hT.1⟩,⟨le_rfl,hq.1⟩⟩,?_⟩
    simp [separation,hp.2.1,hq.2.1,lsrLoss,lsrDot]
  obtain ⟨⟨x,s⟩,⟨⟨hx,hs⟩,gap⟩,top⟩ := cs.exists_isMaxOn ⟨_,ini⟩ continuous_fst.continuousOn
  change x ∈ Set.Icc 0 T at hx
  change s ∈ Set.Icc 0 Z at hs
  change separation X (P x) (Q s) ≤ ε*x at gap
  rcases lt_or_eq_of_le hx.2 with lt | eq
  · have cont : ContinuousOn (fun z => separation X (P x) (Q z)) (Set.Icc 0 Z) :=
      sepCont X continuousOn_const hq.2.2.2.1
    obtain ⟨z,hz,best⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ cont
    obtain ⟨C,A,v,a,hc,hd,ha,hw⟩ := hp.2.2.2.2 x ⟨hx.1,lt.trans_le hT.2⟩
    have cmp := compareAt hc hw.1 (closestCorr hc hq hz best)
    rw [sub_self] at cmp
    have hn := nonpos_of_mul_nonpos_right cmp ha
    have neg : 2 * lsrDot (lsrFit X v) (lsrFit X (P x) - lsrFit X (Q z)) - ε < 0 := by
      linarith
    have d : HasDerivWithinAt (fun t : ℝ => ε*t) ε (Set.Ici x) x := by
      simpa using ((hasDerivAt_id' x).hasDerivWithinAt (s := Set.Ici x)).const_mul ε
    obtain ⟨t,ht,del⟩ := rightDesc ((sepDerv X (Q z) hd).sub d) neg lt
    have hzt : (t,z) ∈ S := by
      refine ⟨⟨⟨hx.1.trans ht.1.le,ht.2.le⟩,hz⟩,?_⟩
      change separation X (P t) (Q z) ≤ ε*t
      have hs' : separation X (P x) (Q z) ≤ separation X (P x) (Q s) := best hs
      change separation X (P t) (Q z) - ε*t < separation X (P x) (Q z) - ε*x at del
      linarith
    exact (ht.1.not_ge (top hzt)).elim
  · exact ⟨s,hs,eq ▸ gap⟩

theorem containsTrajectory {P Q : ℝ → lsrV m} {T U Z : ℝ}
    (hx : lsrDesign X) (hp : lsrIdeal X y U P) (hq : lsrIdeal X y Z Q)
    (hT : T ∈ Set.Icc 0 U) : ∃ z ∈ Set.Icc 0 Z, Q z = P T := by
  have cont : ContinuousOn (fun z => separation X (P T) (Q z)) (Set.Icc 0 Z) :=
    sepCont X continuousOn_const hq.2.2.2.1
  obtain ⟨z,hz,best⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hq.1⟩ cont
  let d := separation X (P T) (Q z)
  have hn : 0 ≤ d := lsrZero _
  have hd : d = 0 := by
    by_contra ne
    have hd : 0 < d := lt_of_le_of_ne hn (Ne.symm ne)
    have ht : 0 < T+1 := by linarith [hT.1]
    obtain ⟨s,hs,le⟩ := barrier hp hq hT (div_pos hd ht)
    have le' : d ≤ d/(T+1)*T := (best hs).trans le
    rw [div_mul_eq_mul_div,le_div_iff₀ ht] at le'
    linarith
  have eq : lsrFit X (P T) = lsrFit X (Q z) := sub_eq_zero.mp (lsrLossZero _ hd)
  exact ⟨z,hz,funext fun j => hx.2.2 univ _ _ eq.symm j (mem_univ _)⟩

theorem uniqueImage {P Q : ℝ → lsrV m} {U Z : ℝ}
    (hx : lsrDesign X) (hp : lsrIdeal X y U P) (hq : lsrIdeal X y Z Q) (b : lsrV m) :
    (∃ t ∈ Set.Icc 0 U, P t = b) ↔ ∃ z ∈ Set.Icc 0 Z, Q z = b := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact containsTrajectory hx hp hq ht
  · rintro ⟨t,ht,rfl⟩
    exact containsTrajectory hx hq hp ht

-- Zero correlations outside A can make signed columns zero. The cone
-- first-order condition uses unit length only for the column being varied.
theorem facePolar {A B : lsrA m} {g p : lsrV m} {j : Fin m}
    (h : lsrHat X A B g p) (hj : j ∈ A) (unit : lsrLoss (X j) = 1) :
    let r := lsrDir X A g - lsrMix X A p
    lsrDot (X j) r ≤ 0 ∧ (j ∈ B → lsrDot (X j) r = 0) := by
  intro r
  let d := lsrDot (X j) r
  have hmin (t : ℝ) (ht : 0 ≤ p j + t) : 0 ≤ t * (t - 2*d) := by
    have h1 := h.2.2.2 _ (lsrLiftCone h.1 hj ht)
    rw [lsrRay,←sub_sub] at h1
    have h2 := lsrDiff r (X j) t
    rw [unit] at h2
    change lsrLoss r ≤ lsrLoss (r-lsrScale t (X j)) at h1
    unfold d
    linarith
  have nonpos : d ≤ 0 := by
    by_contra! pos
    have he := hmin d (add_nonneg (h.1 j hj) pos.le)
    nlinarith
  refine ⟨nonpos,fun hj' => le_antisymm nonpos ?_⟩
  rw [h.2.1] at hj'
  have hp := (mem_filter.mp hj').2
  change 0 ≤ d
  by_contra! neg
  let t := max (-p j) d
  have ht : t < 0 := max_lt (neg_neg_of_pos hp) neg
  have h2 : 0 < t-2*d := by linarith [show d ≤ t from le_max_right _ _]
  exact (mul_neg_of_neg_of_pos ht h2).not_ge (hmin t (by
    linarith [show -p j ≤ t from le_max_left _ _]))

theorem faceData {Y : lsrX n m} {A B : lsrA m} {g p q : lsrV m}
    (unit : ∀ j ∈ A, lsrLoss (Y j) = 1)
    (ha : lsrFace Y A g) (hb : lsrFace Y B q) (h : lsrHat Y A B g p) :
    B ⊆ A ∧ lsrSimplex Y B (lsrNear Y B q) ∧
      ∀ j ∈ A, lsrGauge B q ≤ lsrDot (Y j) (lsrDir Y B q) := by
  have sub : B ⊆ A := h.2.1.symm ▸ filter_subset _ _
  have rep : lsrMix Y A p = lsrMix Y B p := by
    funext i
    symm
    apply sum_subset sub
    intro j hj nj
    have z : p j = 0 := le_antisymm (not_lt.mp (fun pos => nj (h.2.1.symm ▸
      mem_filter.mpr ⟨hj,pos⟩))) (h.1 j hj)
    rw [z,zero_mul]
  have orth := (lsrDown ha hb sub).1
  have eq : lsrMix Y A p = lsrScale (lsrGauge A g / lsrGauge B q) (lsrDir Y B q) := by
    refine lsrSpanUnique ⟨p,rep⟩ orth.1 ?_
    intro j hj
    have h1 := (facePolar h (sub hj) (unit _ (sub hj))).2 hj
    have h2 := orth.2 j hj
    rw [lsrDotSub] at h1 h2
    linarith
  have ga := lsrGaugePos ha
  have gb := lsrGaugePos hb
  refine ⟨sub,lsrSimple hb (Finset.Subset.refl _) ?_ (lsrNearAffine hb),?_⟩
  · have base : lsrCone Y B (lsrMix Y A p) := ⟨p,fun j hj => h.1 _ (sub hj),rep⟩
    have scaled := lsrConeScale base (show 0 ≤ lsrGauge B q ^ 2 / lsrGauge A g by positivity)
    rw [eq,lsrScaleMul,show lsrGauge B q ^ 2 / lsrGauge A g * (lsrGauge A g/lsrGauge B q)
      = lsrGauge B q by field_simp] at scaled
    exact scaled
  · intro j hj
    have he := (facePolar h hj (unit _ hj)).1
    rw [lsrDotSub,eq,lsrDotScaleR,lsrEqual ha hj,sub_nonpos] at he
    field_simp at he
    exact he

noncomputable def stepCorr (X : lsrX n m) (c : lsrV m) (B : lsrA m)
    (q : lsrV m) (t : ℝ) : lsrV m := fun j =>
  c j - t * lsrDot (X j) (lsrStepDir X c B q)

theorem recoverSign {x s : ℝ} (hs : |s| = 1) (hc : 0 < C) (h : s * x = C) :
    |x| = C ∧ lsrSign x = s := by
  rcases (abs_eq one_pos.le).mp hs with rfl|rfl
  · have hx : 0 < x := by linarith
    simp [lsrSign,abs_of_pos hx,hx,not_lt.mpr hx.le]
    linarith
  · have hx : x < 0 := by linarith
    simp [lsrSign,abs_of_neg hx,hx]
    linarith

theorem signUnit {x : ℝ} (hc : 0 < C) (h : |x| = C) : |lsrSign x| = 1 := by
  have hn : x ≠ 0 := abs_pos.mp (h.symm ▸ hc)
  rcases lt_or_gt_of_ne hn with lt|lt
  · simp [lsrSign,lt]
  · simp [lsrSign,lt,not_lt.mpr lt.le]

theorem noEarly {B : lsrA m} {c q : lsrV m} {T : ℝ} {j : Fin m}
    (h : lsrNext X c B C q T) {s : ℝ} (hs : |s| = 1) (nj : j ∉ B)
    (strict : s*c j < C) (ht : t ∈ Set.Ico 0 T) :
    s * stepCorr X c B q t j < C - t*lsrGauge B q := by
  let den := lsrGauge B q - s * lsrDot (X j) (lsrStepDir X c B q)
  have gap : 0 < C-s*c j := sub_pos.mpr strict
  have bound : t * den < C-s*c j := by
    rcases le_or_gt den 0 with hn|hp
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ht.1 hn) gap
    have hit : lsrHit X c B C q j ((C-s*c j)/den) :=
      ⟨nj,div_pos gap hp,s,hs,hp.ne',rfl⟩
    apply (lt_div_iff₀ hp).mp
    rcases h with ⟨_,early⟩|⟨none,_⟩
    · exact ht.2.trans_le (early _ _ hit)
    · exact (none j _ hit).elim
  unfold den at bound
  unfold stepCorr
  linarith

theorem excluded {A B : lsrA m} {c q : lsrV m} {T : ℝ} {j : Fin m}
    (hc : lsrInitial c C A) (h : lsrNext X c B C q T)
    (polar : ∀ i ∈ A, lsrGauge B q ≤
      lsrDot (lsrFlip X (lsrSigns c) i) (lsrStepDir X c B q))
    (nj : j ∉ B) (ht : t ∈ Set.Ico 0 T) {s : ℝ} (hs : |s| = 1) :
    s * stepCorr X c B q t j ≤ C - t*lsrGauge B q ∧
    (s * stepCorr X c B q t j = C - t*lsrGauge B q → j ∈ A ∧ lsrSigns c j = s) := by
  rcases lt_or_eq_of_le ((signedBound (c j) s hs.le).trans (hc.2.1.1 j)) with lt|eq
  · have le := noEarly h hs nj lt ht
    exact ⟨le.le,fun he => (le.ne he).elim⟩
  obtain ⟨ab,sg⟩ := recoverSign hs hc.1 eq
  have hj : j ∈ A := by rw [hc.2.2]; exact mem_filter.mpr ⟨mem_univ _,ab⟩
  have hh := polar _ hj
  rw [lsrFlip,lsrDotScale,show lsrSigns c j = s from sg] at hh
  refine ⟨?_,fun _ => ⟨hj,sg⟩⟩
  unfold stepCorr
  linarith [mul_le_mul_of_nonneg_left hh ht.1]

theorem stepPos {A B : lsrA m} {c q : lsrV m} {T : ℝ}
    (hc : lsrInitial c C A) (h : lsrNext X c B C q T)
    (hb : lsrFace (lsrFlip X (lsrSigns c)) B q)
    (polar : ∀ i ∈ A, lsrGauge B q ≤
      lsrDot (lsrFlip X (lsrSigns c) i) (lsrStepDir X c B q))
    (ht : t ∈ Set.Ico 0 T) : 0 < C - t*lsrGauge B q := by
  by_cases full : ∀ j, j ∈ B
  · rcases h with ⟨⟨i,hit⟩,_⟩|⟨_,eq⟩
    · exact (hit.1 (full _)).elim
    · exact sub_pos.mpr ((lt_div_iff₀ (lsrGaugePos hb)).mp (ht.2.trans_eq eq))
  push Not at full
  obtain ⟨j,nj⟩ := full
  have h1 := (excluded hc h polar nj ht abs_one).1
  have h2 := (excluded hc h polar nj ht (show |(-1:ℝ)| = 1 by norm_num)).1
  rcases lt_or_ge (c j) 0 with neg | pos
  · have lt := noEarly h abs_one nj (by linarith [hc.1]) ht
    linarith
  · have lt := noEarly h (show |(-1:ℝ)| = 1 by norm_num) nj (by linarith [hc.1]) ht
    linarith

-- On a half-open step, all members of B remain tied. Any additional ties
-- retain their original sign and were already present at the left endpoint.
theorem profile {A B : lsrA m} {c q : lsrV m} {T : ℝ}
    (hc : lsrInitial c C A) (h : lsrNext X c B C q T)
    (hb : lsrFace (lsrFlip X (lsrSigns c)) B q) (sub : B ⊆ A)
    (polar : ∀ i ∈ A, lsrGauge B q ≤
      lsrDot (lsrFlip X (lsrSigns c) i) (lsrStepDir X c B q))
    (ht : t ∈ Set.Ico 0 T) :
    let D := C - t*lsrGauge B q
    let e := stepCorr X c B q t
    let H := lsrActive e D
    lsrInitial e D H ∧ B ⊆ H ∧
      ∀ j ∈ H, j ∈ A ∧ lsrSigns c j = lsrSigns e j := by
  intro D e H
  have pos : 0 < D := stepPos hc h hb polar ht
  have onB (j) (hj : j ∈ B) : |e j| = D ∧ lsrSign (e j) = lsrSigns c j := by
    have val : |c j| = C := by
      have he := sub hj
      rw [hc.2.2] at he
      exact (mem_filter.mp he).2
    have slope := lsrEqual hb hj
    rw [lsrFlip,lsrDotScale] at slope
    apply recoverSign (lsrFaceSign hb hj) pos
    change lsrSign (c j) * (c j - t * lsrDot (X j)
      (lsrDir (lsrFlip X (lsrSigns c)) B q)) = C - t * lsrGauge B q
    rw [mul_sub,sigDot,val,mul_left_comm,show lsrSign (c j) * _ = _ from slope]
  have bound (j) : |e j| ≤ D := by
    by_cases hj : j ∈ B
    · exact (onB j hj).1.le
    have h1 := (excluded hc h polar hj ht abs_one).1
    have h2 := (excluded hc h polar hj ht (show |(-1:ℝ)| = 1 by norm_num)).1
    exact abs_le.mpr ⟨by dsimp [e,D]; linarith,by simpa using h1⟩
  obtain ⟨j,hj⟩ := hb.ne
  refine ⟨⟨pos,⟨bound,j,(onB j hj).1⟩,rfl⟩,?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(onB i hi).1⟩
  · intro i hi
    by_cases hi' : i ∈ B
    · exact ⟨sub hi',(onB i hi').2.symm⟩
    have val : |e i| = D := (mem_filter.mp hi).2
    exact (excluded hc h polar hi' ht (signUnit pos val)).2 ((sigDot (e i)).trans val)

theorem onLarger {Y V : lsrX n m} {H B : lsrA m} {u : lsrV n}
    (sub : B ⊆ H) (eq : ∀ i ∈ B, Y i = V i) (simple : lsrSimplex Y B u) :
    lsrSimplex V H u := by
  obtain ⟨p,nn,hs,rfl⟩ := simple
  let r := fun i => if i ∈ B then p i else 0
  refine ⟨r,fun i _ => by unfold r; split; exact nn _ ‹_›; exact le_rfl,?_,?_⟩
  · rw [←sum_subset sub (fun i _ hi => by simp [r,hi])]
    exact (sum_congr rfl (fun i hi => by simp [r,hi])).trans hs
  · funext k
    unfold lsrMix
    rw [←sum_subset sub (fun i _ hi => by simp [r,hi])]
    apply sum_congr rfl
    intro i hi
    simp [r,hi,eq i hi]

theorem keepConstraints {Y V : lsrX n m} {A H B : lsrA m} {q : lsrV m}
    (hb : lsrFace Y B q) (simple : lsrSimplex Y B (lsrNear Y B q))
    (polar : ∀ i ∈ A, lsrGauge B q ≤ lsrDot (Y i) (lsrDir Y B q))
    (sub : B ⊆ H) (eq : ∀ i ∈ H, i ∈ A ∧ Y i = V i) :
    lsrConstraints V H (lsrNear Y B q) := by
  have agree (i) (hi : i ∈ B) : Y i = V i := (eq i (sub hi)).2
  have mix (p) : lsrMix Y B p = lsrMix V B p := by
    ext k
    exact sum_congr rfl (fun i hi => by rw [agree i hi])
  have hf : lsrFace V B q := by
    refine ⟨hb.ne,fun i hi => ?_⟩
    rw [←agree i hi,←mix,hb.gram i hi]
  have dir : lsrDir Y B q = lsrDir V B q := mix _
  refine ⟨onLarger sub agree simple,B,q,sub,hf,?_,?_⟩
  · unfold lsrNear
    rw [dir]
  · intro i hi _
    rw [lsrNear,←dir,←(eq i hi).2,lsrDotScaleR,pow_two]
    exact mul_le_mul_of_nonneg_left (polar i (eq i hi).1) (lsrGaugePos hb).le

def directed (X : lsrX n m) (y : lsrV n) (b v : lsrV m) :=
  let c := lsrCorr X (y-lsrFit X b)
  ∃ C A t, lsrInitial c C A ∧ 0 < t ∧
    lsrConstraints (lsrFlip X (lsrSigns c)) A (lsrScale t (lsrFit X v))

theorem stayOnFace {A B : lsrA m} {b g p q : lsrV m} {T : ℝ}
    (hx : lsrDesign X)
    (c : lsrV m) (eqc : c = lsrCorr X (y-lsrFit X b))
    (hc : lsrInitial c C A) (h : lsrNext X c B C q T)
    (ha : lsrFace (lsrFlip X (lsrSigns c)) A g)
    (hb : lsrFace (lsrFlip X (lsrSigns c)) B q)
    (proj : lsrHat (lsrFlip X (lsrSigns c)) A B g p)
    (ht : t ∈ Set.Ico 0 T) :
    directed X y (lsrRay b t (lsrD (lsrSigns c) B q)) (lsrD (lsrSigns c) B q) := by
  let e := stepCorr X c B q t
  have newcorr : lsrCorr X (y-lsrFit X (lsrRay b t (lsrD (lsrSigns c) B q))) = e := by
    funext j
    rw [lsrFitRay,lsrFitD,lsrRay,←sub_sub,lsrCorr,lsrDotSub,lsrDotScaleR]
    change lsrCorr X (y-lsrFit X b) j - _ = c j - _
    rw [←eqc]
    rfl
  obtain ⟨sub,simple,polar⟩ := faceData (fun _ hj => lsrFaceUnit hx ha hj) ha hb proj
  obtain ⟨init,subset,sg⟩ := profile hc h hb sub polar ht
  unfold directed
  rw [newcorr]
  refine ⟨_,_,_,init,lsrGaugePos hb,?_⟩
  rw [lsrFitD]
  apply keepConstraints hb simple polar subset
  intro i hi
  refine ⟨(sg i hi).1,?_⟩
  unfold lsrFlip
  rw [(sg i hi).2]

theorem stageData {P : lsrTrack n m} (hx : lsrDesign X) (hr : lsrRun lsrMode.stage X y P)
    {k : ℕ} (hk : k < P.L) :
    0 < P.t k ∧ P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrDrift X y P k) ∧
    ∀ t ∈ Set.Ico 0 (P.t k), directed X y
      (lsrRay (P.b k) t (lsrDrift X y P k)) (lsrDrift X y P k) := by
  have start : ∃ M, lsrSup (lsrCC X y P k) M ∧ P.A k = lsrActive (lsrCC X y P k) M := by
    cases k with
    | zero => exact hr.1.2.1
    | succ l =>
      obtain ⟨_,_,_,_,h⟩ := (hr.1.2.2 l (by omega)).2
      rcases h with h | ⟨h,_⟩
      · exact h.2.2
      · contradiction
  obtain ⟨M,hm,he⟩ := start
  obtain ⟨⟨pos,sup,_,hb,face⟩,len,jump,u,step,branch⟩ := hr.1.2.2 k hk
  have hM : M = P.C k := lsrSupUnique hm sup
  subst M
  rw [if_pos rfl] at face
  obtain ⟨g,p,ha,proj⟩ := face
  rcases branch with ⟨eq,_⟩ | ⟨h,_⟩
  · subst u
    refine ⟨len,jump,?_⟩
    intro t ht
    exact stayOnFace hx _ rfl ⟨pos,sup,he⟩ step ha hb proj ht
  · contradiction

-- Glue the segments by unit-speed fitted displacement, using the outgoing
-- derivative at a knot, and retain the exact coefficient image.
def prefixImage (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) (b : lsrV m) :=
  b = P.b k ∨ ∃ l, l < k ∧ ∃ t ∈ Set.Icc 0 (P.t l),
    b = lsrRay (P.b l) t (lsrDrift X y P l)

def realized (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) (Z : ℝ)
    (w : ℝ → lsrV m) :=
  0 ≤ Z ∧ w 0 = 0 ∧ w Z = P.b k ∧ ContinuousOn w (Set.Icc 0 Z) ∧
  (∀ z ∈ Set.Ico 0 Z, ∃ v, HasDerivWithinAt w v (Set.Ici z) z ∧ directed X y (w z) v) ∧
  ∀ b, (∃ z ∈ Set.Icc 0 Z, w z = b) ↔ prefixImage X y P k b

theorem rayStart (p v : lsrV m) : lsrRay p 0 v = p := by
  funext i
  simp [lsrRay,lsrScale]

theorem prefixImageStep {P : lsrTrack n m} {k : ℕ} (ht : 0 < P.t k)
    (jump : P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrDrift X y P k)) (b : lsrV m) :
    prefixImage X y P (k+1) b ↔ prefixImage X y P k b ∨
      ∃ t ∈ Set.Icc 0 (P.t k), b = lsrRay (P.b k) t (lsrDrift X y P k) := by
  constructor
  · rintro (e|⟨l,hl,h⟩)
    · exact Or.inr ⟨P.t k,⟨ht.le,le_rfl⟩,e.trans jump⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
    · exact Or.inl (Or.inr ⟨l,lt,h⟩)
    · exact Or.inr h
  · rintro ((e | ⟨l,hl,h⟩)|h)
    · exact Or.inr ⟨k,by omega,0,⟨le_rfl,ht.le⟩,e.trans (rayStart _ _).symm⟩
    · exact Or.inr ⟨l,by omega,h⟩
    · exact Or.inr ⟨k,by omega,h⟩

theorem extendTrace {P : lsrTrack n m} {k : ℕ} {Z : ℝ} {w : ℝ → lsrV m}
    (old : realized X y P k Z w) (ht : 0 < P.t k)
    (jump : P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrDrift X y P k))
    (tangent : ∀ t ∈ Set.Ico 0 (P.t k), directed X y
      (lsrRay (P.b k) t (lsrDrift X y P k)) (lsrDrift X y P k)) :
    ∃ U q, realized X y P (k+1) U q := by
  obtain ⟨hZ,zero,last,cont,der,img⟩ := old
  let d := lsrDrift X y P k
  let f := fun z => lsrRay (P.b k) (z-Z) d
  let q := fun z => if z < Z then w z else f z
  have right (z) (h : Z ≤ z) : q z = f z := if_neg (not_lt.mpr h)
  have left (z) (h : z ≤ Z) : q z = w z := by
    rcases lt_or_eq_of_le h with lt|rfl
    · exact if_pos lt
    · rw [right _ le_rfl,last]
      simp [f,rayStart]
  have hf (z) : HasDerivAt f d z := by
    have e := (((hasDerivAt_id' z).sub_const Z).smul_const d).const_add (P.b k)
    rw [one_smul] at e
    exact e
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt)
  refine ⟨Z + P.t k,q,add_nonneg hZ ht.le,(left 0 hZ).trans zero,?_,?_,?_,?_⟩
  · rw [right _ (by linarith),jump]
    simp [f,d]
  · rw [←Set.Icc_union_Icc_eq_Icc hZ (show Z ≤ Z+P.t k by linarith)]
    exact (cont.congr (fun z hz => left z hz.2)).union_of_isClosed
      (cf.continuousOn.congr (fun z hz => right z hz.1)) isClosed_Icc isClosed_Icc
  · intro z hz
    rcases lt_or_ge z Z with lt|ge
    · obtain ⟨v,dv,hv⟩ := der z ⟨hz.1,lt⟩
      refine ⟨v,dv.congr_of_eventuallyEq ?_ (left z lt.le),?_⟩
      · have eve : ∀ᶠ u in 𝓝[≥] z, u < Z :=
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds lt)
        exact eve.mono fun u hu => left u hu.le
      · rwa [left z lt.le]
    · refine ⟨d,(hf z).hasDerivWithinAt.congr
        (fun u hu => right _ (ge.trans hu)) (right z ge),?_⟩
      rw [right z ge]
      exact tangent (z-Z) ⟨sub_nonneg.mpr ge,by linarith [hz.2]⟩
  · intro b
    rw [prefixImageStep ht jump,←img]
    constructor
    · rintro ⟨z,hz,eq⟩
      rcases le_total z Z with h|h
      · exact Or.inl ⟨z,⟨hz.1,h⟩,(left z h).symm.trans eq⟩
      · exact Or.inr ⟨z-Z,⟨sub_nonneg.mpr h,by linarith [hz.2]⟩,eq.symm.trans (right z h)⟩
    · rintro (⟨z,hz,eq⟩|⟨t,ht',eq⟩)
      · exact ⟨z,⟨hz.1,by linarith [hz.2]⟩,(left _ hz.2).trans eq⟩
      · refine ⟨Z+t,⟨add_nonneg hZ ht'.1,add_le_add_right ht'.2 Z⟩,?_⟩
        rw [right _ (by linarith [ht'.1]),eq]
        simp [f,d]

theorem realizeAll {P : lsrTrack n m} (hx : lsrDesign X) (hr : lsrRun lsrMode.stage X y P)
    (k : ℕ) (hk : k ≤ P.L) : ∃ U q, realized X y P k U q := by
  induction k with
  | zero =>
    refine ⟨0,fun _ => 0,le_rfl,rfl,hr.1.1.symm,continuousOn_const,?_,?_⟩
    · intro z hz
      exact (hz.2.not_ge hz.1).elim
    · intro b
      simp [prefixImage,hr.1.1,eq_comm]
  | succ k ih =>
    obtain ⟨_,_,old⟩ := ih (by omega)
    obtain ⟨ht,jump,tan⟩ := stageData hx hr (show k < P.L by omega)
    exact extendTrace old ht jump tan

theorem prove_claim_2 : Audit.A3271.claim_2 := by
  intro n m X y P hx _ hr
  obtain ⟨U,w,hU,zero,last,cont,der,img⟩ := realizeAll hx hr P.L le_rfl
  have good : lsrIdeal X y U w := by
    refine ⟨hU,zero,last.symm ▸ hr.2,cont,?_⟩
    intro z hz
    obtain ⟨v,hv,C,A,t,hc,pos,dir⟩ := der z hz
    exact ⟨C,A,v,t,hc,hv,pos,dir⟩
  refine ⟨⟨U,w,good,fun b => (img b).symm⟩,?_⟩
  intro Z q hq b
  exact (img b).symm.trans (uniqueImage hx good hq b)

end Sub.S7698
