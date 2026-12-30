import Audit.A4038
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11205

-- ArXiv math/0406456v2, Lemma 14, local linearity only.
-- The registered active set uses column indices, as in (2.9).
-- Both signs are candidates in (2.13). For y = x1 + t x2 near t = 0
-- their lengths are 1-t and 1+t. The step min is not linear at zero.
-- If uniqueness among signed candidates is separately required, this
-- point is excluded. Continuity and almost-everywhere claims are untouched.
open Audit.A4038 Finset Filter Topology
open scoped Classical

noncomputable def mat18 : lsrX 4 2 :=
  ![![(1:ℝ)/2,1/2,-1/2,-1/2], ![(1:ℝ)/2,-1/2,1/2,-1/2]]

theorem orth18 (i j : Fin 2) : lsrDot (mat18 i) (mat18 j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [mat18,lsrDot,Fin.sum_univ_succ]

theorem expand18 (X : lsrX 4 2) (p : lsrV 2) (A : lsrA 2) (v : lsrV 4) :
    lsrDot v (lsrMix X A p) = ∑ j ∈ A, p j * lsrDot v (X j) := by
  unfold lsrDot lsrMix
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem mix18 (p : lsrV 2) (A : lsrA 2) (i : Fin 2) :
    lsrDot (mat18 i) (lsrMix mat18 A p) = if i ∈ A then p i else 0 := by
  simp [expand18,orth18]

theorem design18 : lsrDesign mat18 := by
  refine ⟨by decide,?_,?_⟩
  · intro j
    exact ⟨by fin_cases j <;> norm_num [mat18,lsrCen,Fin.sum_univ_succ],
      by rw [lsrLoss,orth18,ite_eq_left rfl]⟩
  intro A p q he i hi
  simpa only [mix18,ite_eq_left hi] using congrArg (lsrDot (mat18 i)) he

theorem residual18 (y : lsrV 4) (p : lsrV 2) :
    lsrCorr mat18 (y-lsrFit mat18 p) = lsrCorr mat18 y - p := by
  ext i
  rw [lsrCorr,Pi.sub_apply,lsrCorr,lsrFit]
  simp only [lsrDot,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [show ∑ j, mat18 i j * lsrMix mat18 univ p j = p i by simpa [lsrDot] using mix18 p univ i]

theorem flip18 (s : lsrV 2) (A : lsrA 2) (p : lsrV 2) (i : Fin 2) :
    lsrDot (mat18 i) (lsrMix (lsrFlip mat18 s) A p) = if i ∈ A then p i * s i else 0 := by
  have a (j) : lsrDot (mat18 i) (lsrFlip mat18 s j) = s j * lsrDot (mat18 i) (mat18 j) := by
    simp only [lsrDot,lsrFlip,lsrScale,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [expand18,a,orth18]

theorem sgn18 (x : ℝ) : lsrSign x * |x| = x := by
  unfold lsrSign
  split_ifs with h k
  · rw [abs_of_neg h]; ring
  · rw [abs_of_pos k]; ring
  · linarith

theorem face18 (c : lsrV 2) (A : lsrA 2) (ha : A.Nonempty)
    (hn : ∀ i ∈ A, c i ≠ 0) : lsrFace (lsrFlip mat18 (lsrSigns c)) A 1 := by
  refine ⟨ha,fun i hi => ?_⟩
  have hx : lsrSigns c i * lsrSigns c i = 1 := by
    have := hn i hi
    unfold lsrSigns lsrSign
    split_ifs with h t
    · norm_num
    · norm_num
    · exact (this (le_antisymm (le_of_not_gt t) (le_of_not_gt h))).elim
  have h (v) : lsrDot (lsrFlip mat18 (lsrSigns c) i) v = lsrSigns c i * lsrDot (mat18 i) v := by
    simp only [lsrDot,lsrFlip,lsrScale,mul_sum,mul_assoc]
  rw [h,flip18,ite_eq_left hi,Pi.one_apply,one_mul,hx]

def fits18 (c : lsrV 2) (H : ℝ) (A : lsrA 2) :=
  lsrSup c H ∧ A = lsrActive c H

theorem all18 {c : lsrV 2} {H : ℝ} (he : ∀ i, |c i| = H) :
    fits18 c H univ := by
  refine ⟨⟨fun i => (he i).le,0,he 0⟩,?_⟩
  ext i
  simp [lsrActive,he]

theorem two18 {i j : Fin 2} (ne : j ≠ i) (u : Fin 2) : u = i ∨ u = j := by
  omega

theorem top18 {c : lsrV 2} {i j : Fin 2} (h : |c j| < |c i|) :
    fits18 c |c i| {i} := by
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ h
  refine ⟨⟨?_,i,rfl⟩,?_⟩
  · intro u
    rcases two18 ne u with rfl|rfl
    · exact le_rfl
    · exact h.le
  · ext u
    rcases two18 ne u with rfl|rfl
    · simp [lsrActive]
    · simp [lsrActive,ne,h.ne]

def step18 (c : lsrV 2) (H : ℝ) (A : lsrA 2) (t : ℝ) (e : lsrV 2) :=
  fits18 c H A ∧ 0 < H ∧ 0 < t ∧
  lsrNext mat18 c A H 1 t ∧ e = c - lsrScale t (lsrD (lsrSigns c) A 1)

theorem gauge18 : 0 < lsrGauge (m:=2) univ 1 := by
  simp [lsrGauge]

theorem last18 {c : lsrV 2} {H : ℝ} (he : ∀ i, |c i| = H) (hp : 0 < H) :
    step18 c H univ (H / lsrGauge univ (1 : lsrV 2)) 0 := by
  have hg := gauge18
  refine ⟨all18 he,hp,div_pos hp hg,Or.inr ⟨fun i _ h => h.1 (mem_univ i),rfl⟩,?_⟩
  ext i
  simp only [Pi.zero_apply,Pi.sub_apply,lsrScale,lsrD,mem_univ,ite_true,lsrW,lsrSigns,Pi.one_apply]
  have e : lsrSign (c i) * H = c i := by rw [←he i,sgn18]
  rw [mul_one,← mul_assoc, mul_comm _ (lsrSign _),← mul_div_assoc,e,div_mul_cancel₀ _ hg.ne',sub_self]


noncomputable def reduced18 (c : lsrV 2) (d : ℝ) : lsrV 2 :=
  fun i => lsrSign (c i) * d

theorem absred18 {c : lsrV 2} {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, d ≤ |c i|) :
    ∀ i, |reduced18 c d i| = d := by
  intro i
  rcases hd.eq_or_lt with e|e
  · simp [reduced18,←e]
  · have a := (abs_pos.mp (e.trans_le (h i)))
    have b : |lsrSign (c i)| = 1 := by
      unfold lsrSign
      split_ifs with g f
      · simp
      · simp
      · exact (a (le_antisymm (le_of_not_gt f) (le_of_not_gt g))).elim
    rw [reduced18,abs_mul,b,abs_of_nonneg hd,one_mul]

theorem win18 {c : lsrV 2} {i j : Fin 2} (h : |c j| < |c i|) :
    step18 c |c i| {i} (|c i|-|c j|) (reduced18 c |c j|) := by
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ h
  have hg : lsrGauge {i} (1:lsrV 2) = 1 := by simp [lsrGauge]
  have perp : lsrDot (mat18 j) (lsrStepDir mat18 c {i} 1) = 0 := by
    rw [lsrStepDir,lsrDir,flip18,ite_eq_right (by simpa using ne)]
  have u : 0 < |c i|-|c j| := sub_pos.mpr h
  refine ⟨top18 h,(abs_nonneg _).trans_lt h,u,Or.inl ⟨?_,?_⟩,?_⟩
  · obtain ⟨s,a,b⟩ : ∃ s : ℝ, |s| = 1 ∧ s*c j = |c j| := by
      by_cases he : 0 ≤ c j
      · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg he]⟩
      · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_neg (lt_of_not_ge he)]⟩
    refine ⟨j,by simpa using ne,u,s,a,?_⟩
    simp [hg,perp,b]
  · rintro v t ⟨nv,_,s,hs,_,et⟩
    have vn : v ≠ i := by simpa using nv
    obtain rfl := (two18 ne v).resolve_left vn
    simp only [hg,perp,mul_zero,sub_zero,div_one] at et
    have b := le_abs_self (s*c v)
    rw [abs_mul,hs,one_mul] at b
    linarith
  · ext v
    simp only [Pi.sub_apply,lsrScale,lsrD,lsrW,lsrSigns,hg,Pi.one_apply,one_mul,reduced18]
    rcases two18 ne v with e|e
    · rw [e,ite_eq_left (mem_singleton_self _)]
      linarith [sgn18 (c i)]
    · rw [e,ite_eq_right (by simpa using ne),mul_zero,sub_zero,sgn18]

noncomputable def make18 (y : lsrV 4) (l : ℕ) (r : ℕ → lsrV 2) (A : ℕ → lsrA 2)
    (H t : ℕ → ℝ) : lsrTrack 4 2 where
  L := l
  b i := lsrCorr mat18 y - r i
  A := A
  B := A
  C := H
  t := t
  g _ := 1

theorem build18 {y : lsrV 4} {l : ℕ} {r : ℕ → lsrV 2} {A : ℕ → lsrA 2}
    {H t : ℕ → ℝ}
    (h0 : r 0 = lsrCorr mat18 y) (hl : r l = 0)
    (ha : ∀ k, k ≤ l → fits18 (r k) (H k) (A k))
    (hs : ∀ k, k < l → step18 (r k) (H k) (A k) (t k) (r (k+1))) :
    lsrRun lsrMode.ordinary mat18 y (make18 y l r A H t) := by
  let P := make18 y l r A H t
  have cc (i) : lsrCC mat18 y P i = r i := by
    rw [lsrCC,residual18]
    exact sub_sub_cancel _ _
  refine ⟨⟨by simp [make18,h0],⟨H 0,?_⟩,?_⟩,?_⟩
  · change lsrSup (lsrCC mat18 y P 0) _ ∧ A 0 = lsrActive (lsrCC mat18 y P 0) _
    rw [cc]
    exact ha 0 (Nat.zero_le l)
  · intro k hk
    change k < l at hk
    obtain ⟨⟨sup,ea⟩,hp,ht,hn,er⟩ := hs k hk
    have act : (A k).Nonempty := by
      obtain ⟨i,e⟩ := sup.2
      exact ⟨i,by rw [ea];simp [lsrActive,e]⟩
    have nz (i) (h : i ∈ A k) : r k i ≠ 0 := by
      rw [ea] at h
      have e := (mem_filter.mp h).2
      exact abs_pos.mp (hp.trans_eq e.symm)
    change lsrChoose lsrMode.ordinary mat18 y P k ∧ lsrTransition lsrMode.ordinary mat18 y P k
    constructor
    · simp only [lsrChoose,cc]
      exact ⟨hp,sup,ea.le,face18 _ _ act nz,by simp [P,make18]⟩
    · simp only [lsrTransition,lsrDrift,cc]
      refine ⟨ht,?_,t k,hn,Or.inl ⟨rfl,by simp,H (k+1),?_⟩⟩
      · change lsrCorr mat18 y - r (k+1) = lsrCorr mat18 y - r k +
          lsrScale (t k) (lsrD (lsrSigns (r k)) (A k) 1)
        rw [er]
        ext i
        simp only [Pi.sub_apply,Pi.add_apply]
        ring
      · exact ha (k+1) hk
  · intro i
    change lsrCC mat18 y P l i = 0
    rw [cc,hl,Pi.zero_apply]

theorem tie18 (y : lsrV 4) (H : ℝ) (e : ∀ i, |lsrCorr mat18 y i| = H) :
    ∃ P, lsrRun lsrMode.ordinary mat18 y P := by
  rcases (abs_nonneg (lsrCorr mat18 y 0)).trans_eq (e 0) |>.eq_or_lt with h|h
  · have zero : lsrCorr mat18 y = 0 := by
      ext i
      exact abs_eq_zero.mp ((e i).trans h.symm)
    refine ⟨make18 y 0 (fun _ => 0) (fun _ => univ) (fun _ => 0) (fun _ => 0),
      build18 zero.symm rfl ?_ (by intro i hi;omega)⟩
    exact fun _ _ => all18 (by simp)
  let r := fun k : ℕ => if k = 0 then lsrCorr mat18 y else 0
  let g := fun k : ℕ => if k = 0 then H else 0
  refine ⟨make18 y 1 r (fun _ => univ) g (fun _ => H / lsrGauge univ (1 : lsrV 2)),
    build18 (by simp [r]) (by simp [r]) ?_ ?_⟩
  · intro k _
    by_cases hk : k = 0
    · simpa [g,r,hk] using all18 e
    · exact all18 (by simp [g,r,hk])
  · intro k hk
    obtain rfl : k = 0 := by omega
    simpa [r,g] using last18 e h

def info18 (i : Fin 2) (v : ℝ) (P : lsrTrack 4 2) :=
  P.A 0 = {i} ∧ P.A 1 = univ ∧ P.t 0 = v ∧ lsrCut P 0 = 0 ∧ lsrCut P 1 = 1

theorem strict18 (y : lsrV 4) {i j : Fin 2}
    (h : |lsrCorr mat18 y j| < |lsrCorr mat18 y i|) :
    ∃ P, lsrRun lsrMode.ordinary mat18 y P ∧
      info18 i (|lsrCorr mat18 y i|-|lsrCorr mat18 y j|) P := by
  let c := lsrCorr mat18 y
  let D := |c j|
  let H := |c i|
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ h
  let r := fun k : ℕ => if k = 0 then c else if k = 1 then reduced18 c D else 0
  let g := fun k : ℕ => if k = 0 then H else if k = 1 then D else 0
  let a := fun k : ℕ => if k = 0 then ({i} : lsrA 2) else univ
  let t := fun k : ℕ => if k = 0 then H-D else D / lsrGauge univ (1 : lsrV 2)
  have he := absred18 (c := c) (d := D) (abs_nonneg (c j)) (by
    intro u
    rcases two18 ne u with e|e
    · rw [e];exact h.le
    · rw [e])
  have ha (k : ℕ) : fits18 (r k) (g k) (a k) := by
    by_cases hk : k = 0
    · simpa [r,g,a,hk,H,c] using top18 h
    by_cases hv : k = 1
    · simpa [r,g,a,hv] using all18 he
    rw [show a k = univ by simp [a,hk]]
    exact all18 (by simp [g,r,hk,hv])
  have fst : step18 (r 0) (g 0) (a 0) (t 0) (r 1) := by
    simpa [r,g,a,t,H,c,D] using win18 h
  rcases (abs_nonneg (c j)).eq_or_lt with hz|hp
  · refine ⟨make18 y 1 r a g t, build18 (by simp [r,c]) ?_ (fun k _ => ha k) ?_,?_⟩
    · ext u
      exact abs_eq_zero.mp ((he u).trans hz.symm)
    · intro k hk
      obtain rfl : k = 0 := by omega
      exact fst
    · simp [info18,make18,lsrCut,a,t,c,H,D,Finset.filter_singleton]
  · refine ⟨make18 y 2 r a g t, build18 (by simp [r,c]) (by simp [r]) (fun k _ => ha k) ?_,?_⟩
    · intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with e|e
      · exact e.symm ▸ fst
      · rw [e]
        simpa [r,g,a,t,D] using last18 he hp
    · simp [info18,make18,lsrCut,a,t,c,H,D,show range 2 = {0,1} by decide,filter_insert,Finset.filter_singleton]
      decide

theorem generate18 (y : lsrV 4) :
    ∃ P, lsrRun lsrMode.ordinary mat18 y P ∧ (|lsrCorr mat18 y 1| < |lsrCorr mat18 y 0| →
      info18 0 (|lsrCorr mat18 y 0|-|lsrCorr mat18 y 1|) P) := by
  rcases lt_trichotomy |lsrCorr mat18 y 1| |lsrCorr mat18 y 0| with l|e|r
  · obtain ⟨p,hp,hi⟩ := strict18 y l
    exact ⟨p,hp,fun _ => hi⟩
  · obtain ⟨p,hp⟩ := tie18 y |lsrCorr mat18 y 0| (by
      intro u
      rcases two18 (by decide : (1:Fin 2) ≠ 0) u with he|he
      · rw [he]
      · rw [he,e])
    exact ⟨p,hp,fun l => (l.ne e).elim⟩
  · obtain ⟨p,hp,_⟩ := strict18 y r
    exact ⟨p,hp,fun l => (lt_asymm l r).elim⟩

noncomputable def field18 (y : lsrV 4) : lsrTrack 4 2 := Classical.choose (generate18 y)

theorem ok18 : lsrField mat18 field18 := fun y => (Classical.choose_spec (generate18 y)).1

theorem loc18 (y : lsrV 4) (h : |lsrCorr mat18 y 1| < |lsrCorr mat18 y 0|) :
    lsrEntry field18 1 y = {0} ∧ lsrEntry field18 2 y = univ ∧
    lsrEst mat18 field18 0 y = 0 ∧
    lsrGamma field18 1 y = |lsrCorr mat18 y 0|-|lsrCorr mat18 y 1| := by
  have u : info18 0 (|lsrCorr mat18 y 0| - |lsrCorr mat18 y 1|) (field18 y) :=
    (Classical.choose_spec (generate18 y)).2 h
  obtain ⟨a,b,t,c,d⟩ := u
  have z : (field18 y).b 0 = 0 := (ok18 y).1.1
  refine ⟨by simpa [lsrEntry,c] using a,by simpa [lsrEntry,d] using b,?_,?_⟩
  · ext i
    simp [lsrEst,c,z,lsrFit,lsrMix]
  · simp [lsrGamma,c,d,t]


noncomputable def line18 (t : ℝ) : lsrV 4 := mat18 0 + t • mat18 1

theorem along18 (t : ℝ) :
    lsrCorr mat18 (line18 t) 0 = 1 ∧ lsrCorr mat18 (line18 t) 1 = t := by
  constructor <;> norm_num [lsrCorr,line18,mat18,lsrDot,Fin.sum_univ_succ] <;> ring

theorem stable18 : ∀ᶠ y in 𝓝 (line18 0), |lsrCorr mat18 y 1| < |lsrCorr mat18 y 0| := by
  have a (i : Fin 2) : Continuous (fun y : lsrV 4 => |lsrCorr mat18 y i|) := by
    simp only [lsrCorr,lsrDot,Fin.sum_univ_succ]
    fun_prop
  exact (isOpen_lt (a 1) (a 0)).eventually_mem (by
    change |lsrCorr mat18 (line18 0) 1| < |lsrCorr mat18 (line18 0) 0|
    rw [(along18 0).1,(along18 0).2]
    norm_num)

theorem corner18 :
    ¬ lsrRegular true (lsrGamma field18 1) (line18 0) := by
  intro h
  rw [lsrRegular,ite_eq_left rfl] at h
  obtain ⟨L,hL⟩ := h
  have a : ∀ᶠ t : ℝ in 𝓝 0, L (line18 t) = 1 - |t| := by
    have c : Continuous line18 := by unfold line18; fun_prop
    filter_upwards [c.continuousAt.eventually (hL.and stable18)] with t ht
    rw [←ht.1,(loc18 _ ht.2).2.2.2,(along18 t).1,(along18 t).2,abs_one]
  have z : L (line18 0) = 1 := by simpa using a.self_of_nhds
  obtain ⟨ε,ep,b⟩ := Metric.eventually_nhds_iff.mp a
  obtain ⟨t,tp,te⟩ := exists_between ep
  have u := b (y := t) (by simpa [Real.dist_eq,abs_of_pos tp] using te)
  have v := b (y := -t) (by simpa [Real.dist_eq,abs_of_pos tp] using te)
  have e : line18 t + line18 (-t) = line18 0 + line18 0 := by
    ext i
    simp [line18]
    ring
  have g := congrArg L e
  rw [map_add,map_add,u,v,z,abs_neg,abs_of_pos tp] at g
  linarith

theorem solution : ¬ Audit.A4038.claim_18 := by
  intro T
  have v := loc18 _ stable18.self_of_nhds
  have l : lsrRegular true (lsrEst mat18 field18 0) (line18 0) := by
    rw [lsrRegular,ite_eq_left rfl]
    exact ⟨0,stable18.mono fun y hy => (loc18 y hy).2.2.1⟩
  have f : lsrFixed (lsrEntry field18 1) (line18 0) :=
    stable18.mono (fun y hy => (loc18 y hy).1.trans v.1.symm)
  have r := T 4 2 mat18 field18 design18 ok18 1 (line18 0) 1 true le_rfl (by decide)
    l f (by rw [v.1];decide) (by rw [v.1,v.2.1];decide)
  exact corner18 r.2.1

end Sub.S11205
