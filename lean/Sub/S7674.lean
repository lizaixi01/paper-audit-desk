import Mathlib
import Audit.A3271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7674

open Audit.A3271 Finset Filter Topology
open scoped Classical
variable {n m : ℕ} {X : LX n m} {y : LV n} {b : ℝ → LV m} {a t u v C D : ℝ}

-- The two versions of design, prediction and loss used in the article
-- coincide after identifying the unrestricted mixing sum with the full fit.
theorem pathDesign (hx : lsrDesign X) : lrDesign X := by
  refine ⟨hx.2.1, ?_⟩
  intro d hd
  funext j
  exact hx.2.2 univ d 0 (hd.trans (lsrZeroFit X).symm) j (mem_univ _)

theorem pathOLS {p : LV m} (h : lsrOLS X y p) : lrOLS X y univ p :=
  ⟨fun _ hj => False.elim (hj (mem_univ _)),fun j _ => h j⟩

theorem fittedDual (X : LX n m) (y : LV n) (p q : LV m) :
    lrDot (lrFit X p) (y - lrFit X q) = lrDot (lrC X y (lrFit X q)) p := by
  rw [lrAdj,lrDotComm (lrC _ _ _)]
  rfl

theorem residualId (X : LX n m) (y : LV n) (p q : LV m) :
    lrLoss y (lrFit X q) - lrLoss y (lrFit X p) =
      -2 * lrDot (lrC X y (lrFit X p)) (q-p) + lrSq (lrFit X q - lrFit X p) := by
  have e := lrExpand y (lrFit X p) (lrFit X (q-p)) 1
  rw [fittedDual,lrFitSub] at e
  have a : lrPlus (lrFit X p) 1 (lrFit X q - lrFit X p) = lrFit X q := by
    funext i; simp [lrPlus]
  simpa only [a,one_pow,mul_one] using e

theorem lowerRisk {p q : LV m} (hp : lrLasso X y t p)
    (hq : lrLasso X y u q) (hc : lrMax (lrC X y (lrFit X p)) C) :
    (-2*C) * (u-t) ≤ lrLoss y (lrFit X q) - lrLoss y (lrFit X p) := by
  rw [residualId,lrDotSub]
  nlinarith [lrBudget hc hq.1,lrExtremal hp hc,lrNonneg (lrFit X q-lrFit X p)]

theorem boundActive {p w : LV m} (hx : lrDesign X)
    (hp : lrLasso X y t p) (hw : lrOLS X y univ w)
    (ht : t < lrT w) (hc : lrMax (lrC X y (lrFit X p)) C) : lrT p = t := by
  exact le_antisymm hp.1 (le_of_mul_le_mul_left
    ((lrExtremal hp hc).trans (lrBudget hc le_rfl)) (lrBelowOLS hx hp hw ht hc))

theorem pathConvex {T : ℝ} (hp : ∀ u ∈ Set.Icc (0:ℝ) T, lrLasso X y u (b u)) :
    ConvexOn ℝ (Set.Icc 0 T) (fun t => lrLoss y (lrFit X (b t))) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro r hr s hs a d ha hd sum
  have p := hp _ ((convex_Icc (0:ℝ) T) hr hs ha hd sum)
  simp only [smul_eq_mul] at p ⊢
  have eq : a = 1-d := by linarith
  rw [eq] at p ⊢
  exact lrMixLoss X y (hp _ hr) (hp _ hs) ⟨hd,by linarith⟩ p

theorem pathCont {T : ℝ} (hx : lrDesign X) (j : Fin m)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) T, lrLasso X y u (b u)) :
    ContinuousOn (fun t => lrLoss y (lrFit X (b t))) (Set.Icc 0 T) := by
  have hc := (lrPathCont hx hp j).1
  apply continuousOn_finsetSum
    (f:=fun i : Fin n => fun t => (y i - lrFit X (b t) i) * (y i - lrFit X (b t) i)) univ
  intro i _
  exact (continuousOn_const.sub (hc i)).mul (continuousOn_const.sub (hc i))

theorem maxPath {T : ℝ} (hx : lrDesign X) (j : Fin m)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) T, lrLasso X y u (b u)) :
    ∃ c : ℝ → ℝ, ContinuousOn c (Set.Icc 0 T) ∧ ∀ t, lrMax (lrC X y (lrFit X (b t))) (c t) := by
  let F := fun i : Fin m => fun t => |lrC X y (lrFit X (b t)) i|
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨j,mem_univ _⟩
  refine ⟨univ.sup' ne F,ContinuousOn.finset_sup' ne (fun i _ => (lrPathCont hx hp i).2.abs),?_⟩
  intro t
  rw [Finset.sup'_apply]
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' ne (fun k => F k t)
  exact ⟨fun k => Finset.le_sup' (fun k => F k t) (mem_univ k),i,h.symm⟩

theorem envelope {T : ℝ} (hx : lrDesign X) (j : Fin m)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) T, lrLasso X y u (b u)) (ht : t ∈ Set.Icc 0 T)
    (hc : lrMax (lrC X y (lrFit X (b t))) C) :
    HasDerivWithinAt (fun v => lrLoss y (lrFit X (b v))) (-2*C) (Set.Icc 0 T) t := by
  obtain ⟨c,ct,mc⟩ := maxPath hx j hp
  have eq : c t = C := lsrSupUnique (mc t) hc
  let f := fun v => lrLoss y (lrFit X (b v))
  have ac := ((ct t ht).tendsto.const_mul (-2 : ℝ)).mono_left
    (nhdsWithin_mono t (Set.sdiff_subset (s:=Set.Icc 0 T) (t:={t})))
  rw [eq] at ac
  have lo := ac.min (tendsto_const_nhds (x := -2*C))
  have hi := ac.max (tendsto_const_nhds (x := -2*C))
  rw [min_self] at lo
  rw [max_self] at hi
  have bounds (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) T \ {t}) :
      min (-2*c u) (-2*C) ≤ slope f t u ∧ slope f t u ≤ max (-2*c u) (-2*C) := by
    have a : (-2*C)*(u-t) ≤ f u-f t := lowerRisk (hp _ ht) (hp _ hu.1) hc
    have d : (-2*c u)*(t-u) ≤ f t-f u := lowerRisk (hp _ hu.1) (hp _ ht) (mc _)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show u ≠ t from hu.2) with h|h
    · exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)),
        ((div_le_iff_of_neg (sub_neg.mpr h)).mpr a).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr a),
      ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)).trans (le_max_left _ _)⟩
  exact hasDerivWithinAt_iff_tendsto_slope.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (eventually_mem_nhdsWithin.mono (fun u hu => (bounds u hu).1))
    (eventually_mem_nhdsWithin.mono (fun u hu => (bounds u hu).2)))

-- A pattern records the positive and negative coordinates separately.
abbrev Pattern (m : ℕ) := Finset (Fin m) × Finset (Fin m)
noncomputable def pat (p : LV m) : Pattern m :=
  (univ.filter fun j => 0 < p j, univ.filter fun j => p j < 0)

theorem samePat {p q : LV m} (h : pat p = pat q) (j : Fin m) :
    (0 < p j ↔ 0 < q j) ∧ (p j < 0 ↔ q j < 0) := by
  have a := congrArg (fun s : Pattern m => j ∈ s.1) h
  have d := congrArg (fun s : Pattern m => j ∈ s.2) h
  simpa [pat] using And.intro (Iff.of_eq a) (Iff.of_eq d)

theorem patternInterp {p q : LV m} (h : pat p = pat q) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    pat p = pat (lrPlus p r (q-p)) := by
  have weight : 0 < 1-r := sub_pos.mpr hu
  have same (j) :
      (0 < p j ↔ 0 < lrPlus p r (q-p) j) ∧
      (p j < 0 ↔ lrPlus p r (q-p) j < 0) := by
    have eq : lrPlus p r (q-p) j = (1-r)*p j+r*q j := by
      simp only [lrPlus,Pi.sub_apply];ring
    rw [eq]
    obtain ⟨a,d⟩ := samePat h j
    rcases lt_trichotomy (p j) 0 with l|l|l
    · have z := add_neg (mul_neg_of_pos_of_neg weight l) (mul_neg_of_pos_of_neg hr (d.mp l))
      simp [l,not_lt.mpr l.le,z,not_lt.mpr z.le]
    · have z : q j = 0 := le_antisymm (le_of_not_gt fun e => (a.mpr e).ne' l)
        (le_of_not_gt fun e => (d.mpr e).ne l)
      simp [l,z]
    have z := add_pos (mul_pos weight l) (mul_pos hr (a.mp l))
    simp [l,not_lt.mpr l.le,z,not_lt.mpr z.le]
  apply Prod.ext
  · ext j; simpa [pat] using (same j).1
  ext j; simpa [pat] using (same j).2

theorem patternDual {p q : LV m} (hp : lrLasso X y t p)
    (hc : lrMax (lrC X y (lrFit X p)) C) (same : pat p = pat q) :
    lrDot (lrC X y (lrFit X p)) q = C*lrT q := by
  unfold lrDot lrT
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have h := lrKKT hp hc j
  obtain ⟨a,d⟩ := samePat same j
  rcases lt_trichotomy (q j) 0 with l|l|l
  · have k := d.mpr l
    rw [abs_of_neg k, mul_neg, ←neg_mul] at h
    rw [mul_right_cancel₀ k.ne h,abs_of_neg l]; ring
  · simp [l]
  have k := a.mpr l
  rw [abs_of_pos k] at h
  rw [mul_right_cancel₀ k.ne' h,abs_of_pos l]

theorem interpCorr (X : LX n m) (y : LV n) (p q z : LV m) (r : ℝ) :
    lrDot (lrC X y (lrFit X (lrPlus p r (q-p)))) z =
      (1-r)*lrDot (lrC X y (lrFit X p)) z + r*lrDot (lrC X y (lrFit X q)) z := by
  rw [←fittedDual,←fittedDual,←fittedDual,lrFitAdd,lrFitSub,lrDotSub,lrDotSub,lrDotSub,
    lrDotPlus,lrDotSub]
  ring

theorem interpMinimizer {p q : LV m} {T r : ℝ}
    (hp : lrLasso X y t p) (hq : lrLasso X y u q)
    (pt : lrT p = t) (qu : lrT q = u) (same : pat p = pat q)
    (hc : lrMax (lrC X y (lrFit X p)) C) (hd : lrMax (lrC X y (lrFit X q)) D)
    (hr : 0 ≤ r) (hu : r ≤ 1) (mix : (1-r)*t+r*u = T) :
    lrLasso X y T (lrPlus p r (q-p)) := by
  let w := lrPlus p r (q-p)
  have h (s : LV m) (t' : ℝ) (hs : lrLasso X y t' s)
      (M : ℝ) (hm : lrMax (lrC X y (lrFit X s)) M)
      (a : pat s = pat p) (b : pat s = pat q) :
      lrDot (lrC X y (lrFit X s)) w = M*T := by
    unfold w
    rw [lrDotPlus,lrDotSub,patternDual hs hm a,patternDual hs hm b,pt,qu,←mix]
    ring
  have budget := lrMixT p q hr hu
  rw [pt,qu,mix] at budget
  refine ⟨budget,?_⟩
  intro z hz
  have l : lrDot (lrC X y (lrFit X w)) (z-w) ≤ 0 := by
    rw [lrDotSub,show lrDot (lrC X y (lrFit X w)) z = _ from interpCorr X y p q z r,
      show lrDot (lrC X y (lrFit X w)) w = _ from interpCorr X y p q w r,
      h _ _ hp C hc rfl same,h _ _ hq D hd same.symm rfl]
    exact sub_nonpos.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (lrBudget hc hz) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (lrBudget hd hz) hr))
  apply sub_nonneg.mp
  rw [residualId]
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) l) (lrNonneg _)

theorem patternBetween {w : LV m} (hx : lrDesign X) (i : Fin m) (hw : lrOLS X y univ w)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) (lrT w), lrLasso X y t (b t))
    (ht : t ∈ Set.Ioo (0:ℝ) (lrT w)) (hu : u ∈ Set.Ioo (0:ℝ) (lrT w))
    (same : pat (b t) = pat (b u)) (tl : t < v) (ul : v < u) :
    pat (b v) = pat (b t) := by
  let r := (v-t)/(u-t)
  have pos := sub_pos.mpr (tl.trans ul)
  have lr : 0 < r := div_pos (sub_pos.mpr tl) pos
  have ru : r < 1 := (div_lt_one pos).mpr (by linarith)
  have eq : (1-r)*t+r*u = v := by unfold r;field_simp;ring
  obtain ⟨c,hc⟩ := lrMaxExists (lrC X y (lrFit X (b t))) i
  obtain ⟨d,hd⟩ := lrMaxExists (lrC X y (lrFit X (b u))) i
  have a := hp t ⟨ht.1.le,ht.2.le⟩
  have z := hp u ⟨hu.1.le,hu.2.le⟩
  have m := interpMinimizer a z (boundActive hx a hw ht.2 hc)
    (boundActive hx z hw hu.2 hd) same hc hd lr.le ru.le eq
  have bv := lrUnique hx (hp v ⟨(ht.1.trans tl).le,(ul.trans hu.2).le⟩) m
  rw [bv]
  exact (patternInterp same lr ru).symm

-- Each sign cell is an interval, possibly a singleton. Pick the earliest
-- representative among all remaining cells and cut at the supremum of its cell.
theorem cutPatterns {α : Type} [Fintype α] (f : ℝ → α) (T : ℝ) (nn : 0 ≤ T)
    (between : ∀ {x y z}, x ∈ Set.Ioo (0:ℝ) T → z ∈ Set.Ioo (0:ℝ) T →
      f x = f z → x < y → y < z → f y = f x) :
    ∃ N : ℕ, ∃ s : ℕ → ℝ, s 0 = 0 ∧ s N = T ∧ ∀ k, k < N →
      0 ≤ s k ∧ s k < s (k+1) ∧ s (k+1) ≤ T ∧
      ∃ c, ∀ x ∈ Set.Ioo (s k) (s (k+1)), f x = c := by
  suffices go : ∀ F : Finset α, ∀ a : ℝ, 0 ≤ a → a ≤ T →
      (∀ x ∈ Set.Ioo a T, f x ∈ F) →
      ∃ N : ℕ, ∃ s : ℕ → ℝ, s 0 = a ∧ s N = T ∧ ∀ k, k < N →
        0 ≤ s k ∧ s k < s (k+1) ∧ s (k+1) ≤ T ∧
        ∃ c, ∀ x ∈ Set.Ioo (s k) (s (k+1)), f x = c from
    go univ 0 le_rfl nn (fun _ _ => mem_univ _)
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro a ha ht active
    rcases ht.eq_or_lt with rfl|ht
    · exact ⟨0,fun _ => a,rfl,rfl,fun _ k => by omega⟩
    let V := F.filter fun j => ∃ x ∈ Set.Ioo a T, f x = j
    have pick (c) (hc : c ∈ V) := (mem_filter.mp hc).2
    choose! rep hr using pick
    obtain ⟨q,aq,qt⟩ := exists_between ht
    have used (x) (hx : x ∈ Set.Ioo a T) : f x ∈ V :=
      mem_filter.mpr ⟨active _ hx,x,hx,rfl⟩
    obtain ⟨c,hc,first⟩ := V.exists_min_image rep ⟨f q,used _ ⟨aq,qt⟩⟩
    let S := {x | x ∈ Set.Ioo a T ∧ f x = c}
    have cs : rep c ∈ S := hr c hc
    have bound : BddAbove S := ⟨T,fun _ h => h.1.2.le⟩
    let r := sSup S
    have rc : rep c ≤ r := le_csSup bound cs
    have ar := cs.1.1.trans_le rc
    have rt : r ≤ T := csSup_le ⟨_,cs⟩ (fun _ h => h.1.2.le)
    have global (x) (hx : x ∈ Set.Ioo a T) : x ∈ Set.Ioo (0:ℝ) T := ⟨ha.trans_lt hx.1,hx.2⟩
    have current (x) (hx : x ∈ Set.Ioo a r) : f x = c := by
      rcases lt_trichotomy x (rep c) with l|e|l
      · have h : x ∈ Set.Ioo a T := ⟨hx.1,hx.2.trans_le rt⟩
        have u := used _ h
        have cp := hr (f x) u
        rcases (first _ u).eq_or_lt with e|e
        · exact cp.2.symm.trans ((congrArg f e.symm).trans cs.2)
        exact (between (global _ h) (global _ cp.1) cp.2.symm l e).symm.trans cs.2
      · exact (congrArg f e).trans cs.2
      obtain ⟨z,hz,xz⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,cs⟩) hx.2
      exact (between (global _ cs.1) (global _ hz.1) (cs.2.trans hz.2.symm) l xz).trans cs.2
    have next (x) (hx : x ∈ Set.Ioo r T) : f x ∈ F.erase c := by
      have h : x ∈ Set.Ioo a T := ⟨ar.trans hx.1,hx.2⟩
      exact mem_erase.mpr ⟨fun eq => hx.1.not_ge (le_csSup bound ⟨h,eq⟩),active _ h⟩
    obtain ⟨N,s,h0,hN,hs⟩ := ih (F.erase c) (erase_ssubset (mem_filter.mp hc).1)
      r (ha.trans ar.le) rt next
    refine ⟨N+1,(fun k => Nat.casesOn k a s),rfl,hN,?_⟩
    intro k hk
    cases k with
    | zero =>
      change 0 ≤ a ∧ a < s 0 ∧ s 0 ≤ T ∧ ∃ z, ∀ x ∈ Set.Ioo a (s 0), f x = z
      rw [h0]
      exact ⟨ha,ar,rt,c,current⟩
    | succ k => exact hs k (Nat.lt_of_succ_lt_succ hk)

-- The KKT equalities polarize to an exact secant formula for the loss.
theorem chord {p q : LV m} (hp : lrLasso X y t p) (hq : lrLasso X y u q)
    (pt : lrT p = t) (qu : lrT q = u) (same : pat p = pat q)
    (hc : lrMax (lrC X y (lrFit X p)) C) (hd : lrMax (lrC X y (lrFit X q)) D) :
    lrLoss y (lrFit X q) - lrLoss y (lrFit X p) = -(C+D)*(u-t) := by
  have e (r : LV m) : lrDot (lrFit X p - lrFit X q) (y-lrFit X r) =
      lrDot (lrC X y (lrFit X r)) p - lrDot (lrC X y (lrFit X r)) q := by
    rw [lrDotComm,lrDotSub,lrDotComm _ (lrFit X p),lrDotComm _ (lrFit X q),fittedDual,fittedDual]
  have a := e p
  have d := e q
  rw [patternDual hp hc rfl, patternDual hp hc same, pt, qu] at a
  rw [patternDual hq hd same.symm,patternDual hq hd rfl, pt, qu] at d
  rw [show lrFit X p - lrFit X q = (y-lrFit X q)-(y-lrFit X p) by abel] at a d
  rw [lrDotComm,lrDotSub] at a d
  unfold lrLoss lrSq
  rw [lrDotComm (y-lrFit X p) (y-lrFit X q)] at a
  linarith

theorem patternQuad {w : LV m} {L R : ℝ} (hx : lrDesign X) (i : Fin m)
    (hw : lrOLS X y univ w)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) (lrT w), lrLasso X y t (b t))
    (hl : 0 ≤ L) (hr : R ≤ lrT w) (lr : L < R)
    (same : ∀ t ∈ Set.Ioo L R, ∀ u ∈ Set.Ioo L R, pat (b t) = pat (b u)) :
    ∃ a d e : ℝ, ∀ t ∈ Set.Icc L R, lrLoss y (lrFit X (b t)) = a*t^2+d*t+e := by
  obtain ⟨c,_,hc⟩ := maxPath hx i hp
  let f := fun t => lrLoss y (lrFit X (b t))
  have localOpt (t) (ht : t ∈ Set.Ioo L R) := hp t ⟨hl.trans ht.1.le,ht.2.le.trans hr⟩
  have active (t) (ht : t ∈ Set.Ioo L R) :=
    boundActive hx (localOpt t ht) hw (ht.2.trans_le hr) (hc t)
  have sec (u) (hu : u ∈ Set.Ioo L R) (v) (hv : v ∈ Set.Ioo L R) :
      f v - f u = -(c u + c v)*(v-u) :=
    chord (localOpt _ hu) (localOpt _ hv) (active _ hu) (active _ hv)
      (same _ hu _ hv) (hc _) (hc _)
  obtain ⟨t,lt',tr⟩ := exists_between lr
  obtain ⟨u,tu,ur⟩ := exists_between tr
  have ht : t ∈ Set.Ioo L R := ⟨lt',tr⟩
  have hu : u ∈ Set.Ioo L R := ⟨lt'.trans tu,ur⟩
  let a := (c t - c u)/(u-t)
  let d := -2*c t-2*a*t
  let e := f t+2*c t*t+a*t^2
  let g := fun v => a*v^2+d*v+e
  have heq : Set.EqOn f g (Set.Ioo L R) := by
    intro v hv
    have l : (c t-c v)*(u-t) = (c t-c u)*(v-t) := by
      linarith [sec t ht u hu,sec t ht v hv,sec u hu v hv]
    have h : c t-c v = a*(v-t) := by
      unfold a
      field_simp [sub_ne_zero.mpr tu.ne']
      exact l
    unfold g d e
    linarith [sec t ht v hv,congrArg (fun x => x*(v-t)) h]
  have cont : ContinuousOn f (Set.Icc L R) :=
    (pathCont hx i hp).mono (Set.Icc_subset_Icc hl hr)
  have cont' : ContinuousOn g (Set.Icc L R) := by unfold g; fun_prop
  refine ⟨a,d,e,?_⟩
  intro v hv
  have cl : v ∈ closure (Set.Ioo L R) := by rwa [closure_Ioo lr.ne]
  haveI : (𝓝[Set.Ioo L R] v).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  have hf := ((cont v hv).mono Set.Ioo_subset_Icc_self).tendsto
  have hg := ((cont' v hv).mono Set.Ioo_subset_Icc_self).tendsto
  exact tendsto_nhds_unique (hf.congr' (eventuallyEq_of_mem self_mem_nhdsWithin heq)) hg

theorem arcCurvature {L R : ℝ} {A : Finset (Fin m)}
    (hx : lrDesign X) (hy : lrCentered y) (arc : lsrLassoArc X y L R b A)
    (ht : t ∈ Set.Ioo L R) (g : lsrV m)
    (face : lsrFace (lsrFlip X (lsrSigns (lsrCorr X (y-lsrFit X (b t))))) A g) :
    HasDerivAt (deriv (fun x => lsrRisk X y (b x))) (2*lsrGauge A g ^ 2) t := by
  obtain ⟨hl,span,⟨w,ols,hw⟩,opt,supp⟩ := arc
  have h : lrFace X y b A L R := by
    refine ⟨hx,hy,hl,span,⟨w,pathOLS ols,hw⟩,fun u hu => opt u ⟨hu.1,hu.2.le⟩,?_⟩
    intro u hu j
    rw [← supp u hu]
    simp [lsrSupport]
  let s := lsrSigns (lsrCorr X (y-lsrFit X (b t)))
  let z := fun j => if j ∈ A then g j else 0
  have orient : lrOrient X y (b t) A s := by
    intro j _
    change lsrSign (lrC X y (lrFit X (b t)) j) = lrSign _
    unfold lsrSign lrSign
    split_ifs <;> first | rfl | linarith
  have f : lrAngle X A s z (lsrGauge A g) := by
    have off (j) (hj : j ∉ A) : z j = 0 := by simp [z,hj]
    refine ⟨face.ne,?_,off,?_,lsrGaugePos face,?_⟩
    · intro j hj
      have hj' : |s j| = 1 := lsrFaceSign face hj
      exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hj'
    · intro j hj
      have ez : lrFit (lrSigned X s) z = lsrMix (lsrFlip X s) A g := by
        funext i
        rw [lrFit,← sum_subset (subset_univ A) (fun j _ e => by rw [off j e,zero_mul])]
        exact sum_congr rfl fun k hk => by rw [show z k = g k by simp [z,hk]];rfl
      rw [ez]
      exact face.gram j hj
    · rw [← sum_subset (subset_univ A) (fun j _ e => off j e)]
      have es : (∑ j ∈ A, z j) = ∑ j ∈ A, g j := sum_congr rfl (fun j hj => by simp [z,hj])
      rw [es]
      exact lsrFactor face
  obtain ⟨j,_⟩ := face.ne
  obtain ⟨M,hm⟩ := lrMaxExists (lrC X y (lrFit X (b t))) j
  exact (lrPolyDeriv (S:=fun u => lrLoss y (lrFit X (b u))) ht
    (fun _ hu => lrFaceQuad h ht hu orient f hm)).2

theorem prove_claim_73 : Audit.A3271.claim_73 := by
  intro n m X y b p hx hy ols opt
  let j : Fin m := ⟨0,hx.1⟩
  have hd := pathDesign hx
  have hw := pathOLS ols
  have hp (t) (ht : t ∈ Set.Icc (0:ℝ) (lrT p)) : lrLasso X y t (b t) := opt t ht.1
  refine ⟨pathConvex hp,?_,?_,?_,?_⟩
  · intro s hs t ht le
    exact (hp _ ht).2 _ ((hp _ hs).1.trans le)
  · obtain ⟨N,s,z,last,pieces⟩ := cutPatterns (fun t => pat (b t)) (lrT p)
      (lrTnonneg _) (fun h1 h2 same => patternBetween hd j hw hp h1 h2 same)
    refine ⟨N,s,z,last,?_⟩
    intro k hk
    obtain ⟨hl,lr,hr,c,col⟩ := pieces k hk
    have eq (t) (ht : t ∈ Set.Ioo (s k) (s (k+1))) (u) (hu : u ∈ Set.Ioo (s k) (s (k+1))) :
        pat (b t) = pat (b u) := (col t ht).trans (col u hu).symm
    refine ⟨?_,patternQuad hd j hw hp hl hr lr eq⟩
    obtain ⟨t,lt',tr⟩ := exists_between lr
    refine ⟨lsrSupport (b t),hl,lr,⟨p,ols,hr⟩,fun u hu => opt _ (hl.trans hu.1),?_⟩
    intro u hu
    ext i
    simp only [lsrSupport,mem_filter,mem_univ,true_and]
    have e := samePat (eq u hu t ⟨lt',tr⟩) i
    rw [ne_iff_lt_or_gt,ne_iff_lt_or_gt,e.1,e.2]
  · intro t ht c hc
    exact envelope hd j hp ht hc
  intro L R A arc t ht g face
  exact arcCurvature hd hy arc ht g face

end Sub.S7674
