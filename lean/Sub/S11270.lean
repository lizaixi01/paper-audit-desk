import Audit.A4038
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11270

open Audit.A4038 Finset Filter Topology
open Audit.A4038.lsrMode
open scoped Classical
variable {n m : ℕ} {X : LX n m} {y : LV n} {b : ℝ → LV m} {p : LV m}

lemma splDesign (hx : lsrDesign X) : lrDesign X := by
  refine ⟨hx.2.1, fun w hw => ?_⟩
  funext j
  apply hx.2.2 univ w 0 _ j (mem_univ _)
  change lrFit X w = lrFit X 0
  rw [hw]
  funext i
  simp [lrFit]

lemma splOLS (h : lsrOLS X y p) : lrOLS X y univ p :=
  ⟨fun _ hj => (hj (mem_univ _)).elim,fun _ _ => h _⟩

noncomputable def splC (X : LX n m) (y : LV n) (b : ℝ → LV m) (hm : 0 < m) (t : ℝ) :=
  univ.sup' (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,hm⟩,mem_univ _⟩)
    (fun j => |lrC X y (lrFit X (b t)) j|)

lemma splMax (X : LX n m) (y : LV n) (b : ℝ → LV m) (hm : 0 < m) (t : ℝ) :
    lrMax (lrC X y (lrFit X (b t))) (splC X y b hm t) := by
  let hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  let g := fun j => |lrC X y (lrFit X (b t)) j|
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' hn g
  exact ⟨fun i => Finset.le_sup' g (mem_univ i), j,hj.symm⟩

lemma splCont {T : ℝ} (hx : lrDesign X)
    (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t)) (hm : 0 < m) :
    ContinuousOn (splC X y b hm) (Set.Icc 0 T) := by
  let hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  let g := fun j t => |lrC X y (lrFit X (b t)) j|
  have hc : ∀ j ∈ univ, ContinuousOn (g j) (Set.Icc 0 T) :=
    fun j _ => (lrPathCont hx (fun t (h : t ∈ Set.Icc 0 T) => hb t h.1) j).2.abs
  refine (ContinuousOn.finset_sup' hn hc).congr (fun t _ => ?_)
  simp [splC,Finset.sup'_apply,g]

lemma splLow {s t C : ℝ} {v w : LV m}
    (hs : lrLasso X y s v) (ht : lrLasso X y t w) (hc : lrMax (lrC X y (lrFit X v)) C) :
    (-2*C)*(t-s) ≤ lrLoss y (lrFit X w) - lrLoss y (lrFit X v) := by
  obtain ⟨i,hi⟩ := hc.2
  have hp : 0 ≤ C := (abs_nonneg _).trans hi.le
  have hv : C*s ≤ lrDot (lrFit X v) (y-lrFit X v) := by
    rw [lrAdj]
    simpa only [lrDot,lrC,mul_comm] using lrExtremal hs hc
  have hw : lrDot (lrFit X w) (y-lrFit X v) ≤ C*t :=
    (lsrFitBound (X:=X) (y:=y-lrFit X v) hc w).trans (mul_le_mul_of_nonneg_left ht.1 hp)
  let u := lrFit X w - lrFit X v
  have hu := lrNonneg u
  have he : lrLoss y (lrFit X w) = lrLoss y (lrFit X v) -
      2*(lrDot (lrFit X w) (y-lrFit X v) - lrDot (lrFit X v) (y-lrFit X v)) + lrSq u := by
    have e := lsrLossEq (y-lrFit X v) u
    rw [lsrDotComm, lsrDotSubL] at e
    rw [show y-lrFit X v-u = y-lrFit X w by dsimp [u]; abel] at e
    exact e
  linarith only [he,hv,hw,hu]

lemma splDiff {t T : ℝ} (hx : lrDesign X) (hm : 0 < m)
    (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t)) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun x => lrLoss y (lrFit X (b x))) (-2*splC X y b hm t)
      (Set.Icc 0 T) t := by
  let f := fun x => lrLoss y (lrFit X (b x))
  let g := fun x => -2*splC X y b hm x
  let S := Set.Icc 0 T \ {t}
  have h1 : Tendsto g (𝓝[S] t) (𝓝 (g t)) :=
    ((continuousOn_const.mul (splCont (T:=T) hx hb hm)) t ht).mono_left
      (nhdsWithin_mono _ Set.sdiff_subset)
  have h2 : Tendsto (fun _ : ℝ => g t) (𝓝[S] t) (𝓝 (g t)) := tendsto_const_nhds
  have hh : ∀ᶠ x in 𝓝[S] t, min (g t) (g x) ≤ slope f t x ∧
      slope f t x ≤ max (g t) (g x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx'
    have hne : x ≠ t := hx'.2
    have l : g t * (x-t) ≤ f x - f t :=
      splLow (hb t ht.1) (hb x hx'.1.1) (splMax X y b hm t)
    have u : f x - f t ≤ g x * (x-t) := by
      have h : g x * (t-x) ≤ f t - f x :=
        splLow (hb x hx'.1.1) (hb t ht.1) (splMax X y b hm x)
      linarith only [h]
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with he|he
    · have hn := sub_neg.mpr he
      exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hn).mpr u),
        ((div_le_iff_of_neg hn).mpr l).trans (le_max_left _ _)⟩
    · have hp := sub_pos.mpr he
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀ hp).mpr l),
        ((div_le_iff₀ hp).mpr u).trans (le_max_right _ _)⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hl := h2.min h1
  have hu := h2.max h1
  rw [min_self] at hl
  rw [max_self] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2)

lemma splCurvature {a d t : ℝ} {A : Finset (Fin m)} {g : LV m} (hx : lrDesign X)
    (hy : lrCentered y) (ha : lsrLassoArc X y a d b A) (ht : t ∈ Set.Ioo a d)
    (hg : lsrFace (lsrFlip X (lsrSigns (lrC X y (lrFit X (b t))))) A g) :
    HasDerivAt (deriv (fun u => lrLoss y (lrFit X (b u)))) (2*lsrGauge A g ^ 2) t := by
  obtain ⟨h0,had,⟨z,hz,hd⟩,hu,hs⟩ := ha
  have hf : lrFace X y b A a d := by
    refine ⟨hx,hy,h0,had,⟨z,splOLS hz,hd⟩,fun x h => hu x ⟨h.1,h.2.le⟩,?_⟩
    intro x h j
    rw [← hs x h]
    simp [lsrSupport]
  let c := lrC X y (lrFit X (b t))
  let s := lsrSigns c
  let w := fun j => if j ∈ A then g j else 0
  have ho : lrOrient X y (b t) A s := by
    intro j _
    change lsrSign (c j) = lrSign (c j)
    rcases lt_trichotomy (c j) 0 with h|h|h
    · simp [lsrSign,lrSign,h,not_lt.mpr h.le]
    · simp [lsrSign,lrSign,h]
    · simp [lsrSign,lrSign,h,not_lt.mpr h.le]
  have hw : lrAngle X A s w (lsrGauge A g) := by
    refine ⟨hg.ne,fun j hj => (abs_eq zero_le_one).mp (lsrFaceSign hg hj),
      fun j hj => by simp [w,hj],?_,lsrGaugePos hg,?_⟩
    · have e : lrFit (lrSigned X s) w = lsrMix (lsrFlip X s) A g := by
        funext i
        change (∑ j, w j * lsrFlip X s j i) = ∑ j ∈ A, g j * lsrFlip X s j i
        simp [w,ite_mul,Finset.sum_ite_mem]
      intro j hj
      rw [e]
      exact hg.gram j hj
    · simp only [w,Finset.sum_ite_mem,Finset.univ_inter]
      exact lsrFactor hg
  obtain ⟨i,_⟩ := hg.ne
  obtain ⟨C,hc⟩ := lrMaxExists c i
  exact ((auxprove_Display73 n m X y hx hy).2 b A a d hf t ht s w _ C ho hw hc).2.2

noncomputable def splS (i : Fin 3) : ℝ := if i = 0 then 0 else if i = 1 then 1 else -1

def splCell (X : LX n m) (y : LV n) (b : ℝ → LV m) (hm : 0 < m) (T : ℝ)
    (σ : Fin m → Fin 3) : Set ℝ :=
  {t | (t ∈ Set.Icc 0 T ∧ lrT (b t) = t) ∧ ∀ j,
    |b t j| = splS (σ j)*b t j ∧
    splS (σ j)*lrC X y (lrFit X (b t)) j = |splS (σ j)| * splC X y b hm t}

lemma splCompact (hx : lrDesign X) (hy : lrCentered y)
    (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t)) (hm : 0 < m) (T : ℝ)
    (σ : Fin m → Fin 3) : IsCompact (splCell X y b hm T σ) := by
  let I := Set.Icc (0:ℝ) T
  have hc : ContinuousOn b I :=
    ((prove_claim_70 n m X y hx hy).2.2 b hb).1.mono (fun _ h => h.1)
  have he (j : Fin m) : ContinuousOn (fun t => b t j) I :=
    (continuous_apply j).comp_continuousOn hc
  have hl : ContinuousOn (fun t => lrT (b t)) I :=
    continuousOn_finsetSum univ (fun j _ => (he j).abs)
  have hu : IsClosed I := isClosed_Icc
  let P := fun (j : Fin m) (t : ℝ) => |b t j| = splS (σ j)*b t j
  let Q := fun (j : Fin m) (t : ℝ) =>
    splS (σ j)*lrC X y (lrFit X (b t)) j = |splS (σ j)| * splC X y b hm t
  have hp (j) : IsClosed {t | t ∈ I ∧ P j t} :=
    hu.isClosed_eq (he j).abs (continuousOn_const.mul (he j))
  have hq (j) : IsClosed {t | t ∈ I ∧ Q j t} :=
    hu.isClosed_eq (continuousOn_const.mul
      (lrPathCont hx (fun t (h : t ∈ I) => hb t h.1) j).2)
      (continuousOn_const.mul (splCont hx hb hm))
  refine (isCompact_Icc (a:=(0:ℝ)) (b:=T)).of_isClosed_subset ?_ (fun _ h => h.1.1)
  have heq : splCell X y b hm T σ =
      {t | t ∈ I ∧ lrT (b t) = t} ∩
      ⋂ j, ({t | t ∈ I ∧ P j t} ∩ {t | t ∈ I ∧ Q j t}) := by
    ext t
    simp only [splCell,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.1,fun j => ⟨⟨h.1.1,(h.2 j).1⟩,h.1.1,(h.2 j).2⟩⟩,
      fun h => ⟨h.1,fun j => ⟨(h.2 j).1.2,(h.2 j).2.2⟩⟩⟩
  rw [heq]
  exact (hu.isClosed_eq hl continuousOn_id).inter (isClosed_iInter fun j => (hp j).inter (hq j))

lemma splCover (hx : lrDesign X) (hp : lrOLS X y univ p)
    (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t)) (hm : 0 < m)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (lrT p)) :
    ∃ σ, t ∈ splCell X y b hm (lrT p) σ := by
  let C := splC X y b hm t
  let c := lrC X y (lrFit X (b t))
  have he := splMax X y b hm t
  have hl := hb t ht.1.le
  have hpos : 0 < C := lrBelowOLS hx hl hp ht.2 he
  have hk : ∀ j, c j*b t j = C*|b t j| := lrKKT hl he
  have hs : lrT (b t) = t := by
    apply le_antisymm hl.1
    apply le_of_mul_le_mul_left _ hpos
    refine (lrExtremal hl he).trans_eq ?_
    rw [lrDot,lrT,mul_sum]
    exact sum_congr rfl (fun j _ => hk j)
  refine ⟨fun j => if b t j = 0 then 0 else if 0 < b t j then 1 else 2,
    ⟨⟨ht.1.le,ht.2.le⟩,hs⟩,fun j => ?_⟩
  rcases lt_trichotomy (b t j) 0 with h|h|h
  · have e : c j = -C := mul_right_cancel₀ h.ne (by
      rw [hk,abs_of_neg h]; ring)
    change lrC X y (lrFit X (b t)) j = -splC X y b hm t at e
    norm_num [h.ne,not_lt.mpr h.le,splS,abs_of_neg h,e]
  · simp [h,splS]
  · have e : c j = C := mul_right_cancel₀ h.ne' (by rw [hk,abs_of_pos h])
    change lrC X y (lrFit X (b t)) j = splC X y b hm t at e
    norm_num [h.ne',h,splS,abs_of_pos h,e]

lemma splPoint {s z c C : ℝ} (i : Fin 3) (hs : s = splS i)
    (hz : |z| = s*z) (hc : s*c = |s| * C) : c*z = C*|z| := by
  subst s
  fin_cases i <;> norm_num [splS] at hz hc ⊢
  · simp [hz]
  · rw [abs_of_nonneg hz,hc]
  · rw [abs_of_nonpos hz,show c = -C by linarith]; ring

lemma splCross {hm : 0 < m} {s u T : ℝ} {σ : Fin m → Fin 3}
    (hs : s ∈ splCell X y b hm T σ) (hu : u ∈ splCell X y b hm T σ) :
    lrDot (lrFit X (b u)) (y-lrFit X (b s)) = splC X y b hm s * u := by
  rw [lrAdj,←show splC X y b hm s * lrT (b u) = splC X y b hm s * u from congrArg (splC X y b hm s * ·) hu.1.2,lrT,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_comm]
  exact splPoint (σ j) rfl (hu.2 j).1 (hs.2 j).2

lemma splDots (x z v y : LV n) (r : ℝ) :
    lrDot (lrPlus x r (z-x)) v = (1-r)*lrDot x v + r*lrDot z v ∧
    lrDot v (y-lrPlus x r (z-x)) = (1-r)*lrDot v (y-x) + r*lrDot v (y-z) := by
  constructor <;>
    simp only [lrDot,lrPlus,Pi.sub_apply,mul_sum,← sum_add_distrib] <;>
    apply sum_congr rfl <;> intro j _ <;> ring

lemma splOpt {t : ℝ} {v : LV m} (hv : lrT v ≤ t)
    (hi : ∀ w, lrT w ≤ t → lrDot (lrFit X w) (y-lrFit X v) ≤
      lrDot (lrFit X v) (y-lrFit X v)) : lrLasso X y t v := by
  refine ⟨hv,fun w hw => ?_⟩
  have he := lsrLossEq (y-lrFit X v) (lrFit X w-lrFit X v)
  rw [lsrDotComm,lsrDotSubL,show y-lrFit X v-(lrFit X w-lrFit X v) = y-lrFit X w by abel] at he
  change lrLoss y (lrFit X w) = lrLoss y (lrFit X v) -
    2*(lrDot (lrFit X w) (y-lrFit X v)-lrDot (lrFit X v) (y-lrFit X v)) +
    lrSq (lrFit X w-lrFit X v) at he
  linarith only [hi w hw,he,lrNonneg (lrFit X w-lrFit X v)]

lemma splChord {hm : 0 < m} {s u T r : ℝ} {σ : Fin m → Fin 3} (hx : lrDesign X)
    (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t)) (hs : s ∈ splCell X y b hm T σ)
    (hu : u ∈ splCell X y b hm T σ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    b ((1-r)*s+r*u) = lrPlus (b s) r (b u-b s) := by
  let t := (1-r)*s+r*u
  have hr' := sub_nonneg.mpr hr.2
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hr' hs.1.1.1) (mul_nonneg hr.1 hu.1.1.1)
  apply lrUnique hx (hb t ht)
  apply splOpt
  · exact (lrMixT (b s) (b u) hr.1 hr.2).trans_eq (by rw [hs.1.2,hu.1.2])
  intro w hw
  have hle (x : ℝ) : lrDot (lrFit X w) (y-lrFit X (b x)) ≤ splC X y b hm x * t := by
    have hc := splMax X y b hm x
    obtain ⟨j,hj⟩ := hc.2
    exact (lsrFitBound (X:=X) (y:=y-lrFit X (b x)) hc w).trans
      (mul_le_mul_of_nonneg_left hw ((abs_nonneg _).trans hj.le))
  rw [lrFitAdd,lrFitSub,(splDots _ _ _ _ _).2,(splDots _ _ _ _ _).2,
    (splDots _ _ _ y _).1,(splDots _ _ _ y _).1,splCross hs hs,splCross hs hu,
    splCross hu hs,splCross hu hu]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hle s) hr')
    (mul_le_mul_of_nonneg_left (hle u) hr.1)).trans_eq ?_
  dsimp [t]
  ring

lemma splNZ {x z v r : ℝ} (h : |x| = v*x) (k : |z| = v*z)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    x+r*(z-x) ≠ 0 ↔ (x ≠ 0 ∨ z ≠ 0) := by
  constructor
  · contrapose!
    rintro ⟨rfl,rfl⟩
    ring
  · intro hn he
    have hz : (1-r)*|x| + r*|z| = 0 := by
      rw [h,k]
      exact (show (1-r)*(v*x) + r*(v*z) = v*(x+r*(z-x)) by ring).trans (by rw [he,mul_zero])
    rcases hn with h|h
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr.2) (abs_pos.mpr h))
        (mul_nonneg hr.1.le (abs_nonneg z))).ne hz.symm
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2.le) (abs_nonneg x))
        (mul_pos hr.1 (abs_pos.mpr h))).ne hz.symm

def splPiece (X : LX n m) (y : LV n) (b : ℝ → LV m) (a d : ℝ) : Prop :=
  (∃ A, lsrLassoArc X y a d b A) ∧
    ∃ c e g : ℝ, ∀ x ∈ Set.Icc a d, lrLoss y (lrFit X (b x)) = c*x^2+e*x+g

lemma splPoly (s u v w q : ℝ) : ∃ c e g : ℝ, ∀ x : ℝ,
    let r := (x-s)/(u-s)
    (1-r)*v+r*w-r*(1-r)*q = c*x^2+e*x+g := by
  let z := (u-s)⁻¹
  refine ⟨z^2*q,z*(w-v-q)-2*s*z^2*q,v-s*z*(w-v-q)+s^2*z^2*q,fun x => ?_⟩
  dsimp [z]
  simp only [div_eq_mul_inv]
  ring

lemma splArc {hm : 0 < m} {s u a d : ℝ} {σ : Fin m → Fin 3} (hx : lrDesign X)
    (hp : lsrOLS X y p) (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t))
    (hs : s ∈ splCell X y b hm (lrT p) σ) (hu : u ∈ splCell X y b hm (lrT p) σ)
    (hsa : s ≤ a) (had : a < d) (hdu : d ≤ u) : splPiece X y b a d := by
  have h0 := hs.1.1.1.trans hsa
  have h1 := hdu.trans hu.1.1.2
  have hpos := sub_pos.mpr (lt_of_le_of_lt hsa (had.trans_le hdu))
  let r := fun x => (x-s)/(u-s)
  have he (x : ℝ) (hx' : x ∈ Set.Icc a d) :
      b x = lrPlus (b s) (r x) (b u-b s) := by
    have hr : r x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (hsa.trans hx'.1)) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (hx'.2.trans hdu) s)⟩
    have ht : (1-r x)*s+r x*u = x := by
      dsimp [r]
      field_simp
      ring
    simpa only [ht] using splChord hx hb hs hu hr
  constructor
  · refine ⟨lsrSupport (b s) ∪ lsrSupport (b u),h0,had,⟨p,hp,h1⟩,
      fun x hx' => hb x (h0.trans hx'.1),?_⟩
    intro x hx'
    have hr : r x ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr (lt_of_le_of_lt hsa hx'.1)) hpos,
        (div_lt_one hpos).mpr (sub_lt_sub_right (hx'.2.trans_le hdu) s)⟩
    ext j
    rw [he x ⟨hx'.1.le,hx'.2.le⟩]
    simp only [lsrSupport,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and]
    exact splNZ (hs.2 j).1 (hu.2 j).1 hr
  · obtain ⟨c,e,g,hg⟩ := splPoly s u (lrLoss y (lrFit X (b s))) (lrLoss y (lrFit X (b u)))
      (lrSq (lrFit X (b u)-lrFit X (b s)))
    refine ⟨c,e,g,fun x hx' => ?_⟩
    rw [he x hx',lrFitAdd,lrFitSub,lrMixSq]
    exact hg x

def splChain (P : ℝ → ℝ → Prop) (a d : ℝ) :=
  ∃ N : ℕ, ∃ t : ℕ → ℝ, t 0 = a ∧ t N = d ∧ ∀ k, k < N → P (t k) (t (k+1))

lemma splJoin {P : ℝ → ℝ → Prop} {a x d : ℝ} (h : splChain P a x)
    (h' : splChain P x d) : splChain P a d := by
  obtain ⟨N,t,h0,hN,hp⟩ := h
  obtain ⟨M,u,g0,gM,gp⟩ := h'
  let v := fun k => if k ≤ N then t k else u (k-N)
  have hL (k : ℕ) (hk : k ≤ N) : v k = t k := by simp [v,hk]
  have hR (k : ℕ) (hk : N ≤ k) : v k = u (k-N) := by
    rcases eq_or_lt_of_le hk with rfl|he
    · simp [v,hN,g0]
    · simp [v,not_le.mpr he]
  refine ⟨N+M,v,(hL 0 (Nat.zero_le _)).trans h0,?_,fun k hk => ?_⟩
  · rw [hR _ (by omega),Nat.add_sub_cancel_left,gM]
  · by_cases hl : k < N
    · rw [hL k hl.le,hL _ hl]
      exact hp k hl
    · rw [hR k (by omega),hR (k+1) (by omega), show k+1-N = k-N+1 by omega]
      exact gp (k-N) (by omega)

lemma splPartition {T : ℝ} {P : ℝ → ℝ → Prop} (K : Finset ℝ) (a d : ℝ)
    (ha : 0 ≤ a) (hd : d ≤ T) (had : a ≤ d)
    (h : ∀ l r, a ≤ l → l < r → r ≤ d → (∀ x ∈ K, x ∉ Set.Ioo l r) → P l r) :
    splChain P a d := by
  induction K using Finset.induction_on generalizing a d with
  | empty =>
    rcases eq_or_lt_of_le had with he|he
    · exact ⟨0,fun _ => a,rfl,he,fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    · refine ⟨1,fun k => if k = 0 then a else d,rfl,by simp,?_⟩
      intro k hk
      have h0 : k = 0 := by omega
      subst k
      simpa using h a d le_rfl he le_rfl (by simp)
  | @insert x K _ ih =>
    by_cases hi : x ∈ Set.Ioo a d
    · refine splJoin (ih a x ha (hi.2.le.trans hd) hi.1.le ?_)
        (ih x d (ha.trans hi.1.le) hd hi.2.le ?_)
      · intro l r hl hr he hh
        apply h l r hl hr (he.trans hi.2.le)
        intro u hu hu'
        rcases Finset.mem_insert.mp hu with rfl|hm
        · exact (not_lt.mpr he) hu'.2
        · exact hh u hm hu'
      · intro l r hl hr he hh
        apply h l r (hi.1.le.trans hl) hr he
        intro u hu hu'
        rcases Finset.mem_insert.mp hu with rfl|hm
        · exact (not_lt.mpr hl) hu'.1
        · exact hh u hm hu'
    · refine ih a d ha hd had (fun l r hl hr he hh => h l r hl hr he ?_)
      intro u hu hu'
      rcases Finset.mem_insert.mp hu with rfl|hm
      · exact hi ⟨hl.trans_lt hu'.1, hu'.2.trans_le he⟩
      · exact hh u hm hu'

lemma splKnots (hx : lrDesign X) (hy : lrCentered y)
    (hp : lsrOLS X y p) (hb : ∀ t, 0 ≤ t → lrLasso X y t (b t)) (hm : 0 < m) :
    splChain (splPiece X y b) 0 (lrT p) := by
  let B := splCell X y b hm (lrT p)
  let K := (univ.image fun σ => sInf (B σ)) ∪ (univ.image fun σ => sSup (B σ))
  have hp0 : 0 ≤ lrT p := sum_nonneg (fun j _ => abs_nonneg (p j))
  apply splPartition K 0 (lrT p) le_rfl le_rfl hp0
  intro a d ha had hd hf
  let t := (a+d)/2
  have h1 : a < t := by dsimp [t]; linarith
  have h2 : t < d := by dsimp [t]; linarith
  obtain ⟨σ,hσ⟩ := splCover hx (splOLS hp) hb hm
      (show t ∈ Set.Ioo 0 (lrT p) from ⟨ha.trans_lt h1,h2.trans_le hd⟩)
  have hc : IsCompact (B σ) := splCompact hx hy hb hm _ _
  have hn : (B σ).Nonempty := ⟨t,hσ⟩
  have hl : sInf (B σ) ≤ a := by
    by_contra! he
    exact hf _ (mem_union_left _ (mem_image_of_mem _ (mem_univ σ)))
      ⟨he,(csInf_le hc.bddBelow hσ).trans_lt h2⟩
  have hr : d ≤ sSup (B σ) := by
    by_contra! he
    exact hf _ (mem_union_right _ (mem_image_of_mem _ (mem_univ σ)))
      ⟨h1.trans_le (le_csSup hc.bddAbove hσ),he⟩
  exact splArc hx hp hb (hc.sInf_mem hn) (hc.sSup_mem hn) hl had hr

theorem solution : Audit.A4038.claim_73 := by
  intro n m X y b p hx hy hp hb
  have hd := splDesign hx
  have hl : ∀ t, 0 ≤ t → lrLasso X y t (b t) := hb
  refine ⟨⟨convex_Icc _ _,?_⟩,?_,splKnots hd hy hp hl hx.1,?_,?_⟩
  · intro s hs t ht a r ha hr he
    have he' : a = 1-r := by linarith
    subst a
    have hu : 0 ≤ (1-r)*s+r*t := add_nonneg (mul_nonneg ha hs.1) (mul_nonneg hr ht.1)
    exact (auxprove_Display73 n m X y hd hy).1 s t r (b s) (b t) _
      (hl s hs.1) (hl t ht.1) ⟨hr,by linarith⟩ (hl _ hu)
  · intro s hs t ht he
    exact (hl t ht.1).2 (b s) ((hl s hs.1).1.trans he)
  · intro x ht C hc
    have h : C = splC X y b hx.1 x := lsrSupUnique hc (splMax X y b hx.1 x)
    rw [h]
    exact splDiff hd hx.1 hl ht
  · intro a d A ha x ht g hg
    exact splCurvature hd hy ha ht hg

end Sub.S11270
