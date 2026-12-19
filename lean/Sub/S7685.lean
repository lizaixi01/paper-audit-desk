import Mathlib
import Audit.A3271

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7685

open Audit.A3271 Finset Filter Topology
open scoped Classical
variable {n m : ℕ} {X : LX n m} {y : LV n} {b : ℝ → LV m} {a t u v C D : ℝ}

-- Each clean step in fitted coordinates follows the specified unit direction.
theorem fitStep {P : lsrTrack n m} (h : lsrClean X y P) {k : ℕ} (hk : k < P.L) :
    lsrFit X (P.b (k+1)) = lsrRay (lsrFit X (P.b k)) (P.t k)
      (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) := by
  obtain ⟨_,he,_,hb⟩ := h.2.2 k hk
  rw [hb,lsrFitRay,lsrDrift,he,lsrFitD]
  rfl

theorem firstOne {X : lsrX n 2} {c g : lsrV 2} {A : lsrA 2} (hx : lsrDesign X)
    (h : lsrInitial c C A) (hf : lsrFace (lsrFlip X (lsrSigns c)) A g)
    (gt : c 0 > |c 1|) :
    A = {0} ∧ C = c 0 ∧ lsrGauge A g = 1 ∧ lsrStepDir X c A g = X 0 := by
  have lt : 0 < c 0 := lt_of_le_of_lt (abs_nonneg _) gt
  have hC : C = c 0 := by
    obtain ⟨j,hj⟩ := h.2.1.2
    have l := h.2.1.1 0
    rw [abs_of_pos lt] at l
    fin_cases j
    · exact hj.symm.trans (abs_of_pos lt)
    · change |c 1| = C at hj;linarith
  have hA : A = {0} := by
    rw [h.2.2,hC]
    ext i
    fin_cases i <;> simp [lsrActive,abs_of_pos lt,gt.ne]
  have hy : lsrFlip X (lsrSigns c) 0 = X 0 := by
    funext i; simp [lsrFlip,lsrScale,lsrSigns,lsrSign,lt,not_lt.mpr lt.le]
  have gram := hf.gram 0 (by simp [hA])
  have gg : g 0 = 1 := by
    have eq : lsrMix (lsrFlip X (lsrSigns c)) A g = lsrScale (g 0) (X 0) := by
      funext i; simp [lsrMix,hA,hy,lsrScale]
    rw [eq,hy,lsrDotScaleR,show lsrDot (X 0) (X 0) = 1 from (hx.2.1 0).2,mul_one] at gram
    exact gram
  have ga : lsrGauge A g = 1 := by simp [lsrGauge,hA,gg]
  refine ⟨hA,hC,ga,?_⟩
  funext i
  simp only [lsrStepDir,lsrDir,lsrW,ga]
  simp [lsrMix,hA,hy,gg,lsrScale]

theorem twinHit {X : lsrX n 2} {c g : lsrV 2} {A : lsrA 2}
    (hx : lsrDesign X) (h : lsrInitial c C A) (hf : lsrFace (lsrFlip X (lsrSigns c)) A g)
    (next : lsrNext X c A C g t) (gt : c 0 > |c 1|)
    (pos : 0 < c 1 - t*lsrDot (X 1) (X 0)) :
    c 0 - t * lsrDot (X 0) (X 0) = c 1 - t * lsrDot (X 1) (X 0) := by
  obtain ⟨hA,hC,ga,dir⟩ := firstOne hx h hf gt
  let r := lsrDot (X 1) (X 0)
  have den : 0 < 1-r := sub_pos.mpr (lsrUnitDistinct hx (j:=0) (k:=1) (by decide))
  have cand : lsrHit X c A C g 1 ((C-c 1)/(1-r)) := by
    refine ⟨by simp [hA],div_pos (sub_pos.mpr (hC.symm ▸ (lt_of_le_of_lt (le_abs_self _) gt))) den,
      1,abs_one,?_⟩
    simp only [ga,dir,one_mul]
    exact ⟨den.ne',rfl⟩
  rcases next with ⟨⟨j,hj⟩,small⟩ | ⟨no,_⟩
  · have l := (le_div_iff₀ den).mp (small _ _ cand)
    obtain ⟨nj,_,s,hs,k,e⟩ := hj
    have j1 : j = 1 := by fin_cases j; simp [hA] at nj; rfl
    change t = (C-s*c j)/(lsrGauge A g - s * lsrDot (X j) (lsrStepDir X c A g)) at e
    replace e := (eq_div_iff k).mp e
    rw [j1,ga,dir] at e
    rw [show lsrDot (X 0) (X 0) = 1 from (hx.2.1 0).2]
    unfold r at l
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl <;> linarith
  · exact (no _ _ cand).elim

theorem two_steps {X : lsrX n 2} {z : lsrV n} {P : lsrTrack n 2}
    (hx : lsrDesign X) (hz : lsrProj X univ y z) (run : lsrRun lsrMode.ordinary X y P)
    (len : P.L = 2) (gt : lsrDot (X 0) z > |lsrDot (X 1) z|)
    (pos : lsrDot (X 1) (z-lsrFit X (P.b 1)) > 0) :
    let v := lsrFit X (P.b 1)
    let w := lsrFit X (P.b 2)
    lsrFit X (P.b 0) = 0 ∧ v = lsrScale (P.t 0) (X 0) ∧
    lsrDot (X 0) (z-v) = lsrDot (X 1) (z-v) ∧
    ∃ u, lsrLoss u = 1 ∧ lsrDot (X 0) u = lsrDot (X 1) u ∧
      w = lsrRay v (P.t 1) u ∧ w = z := by
  intro v w
  have clean := lsrCleanOfRun run (by decide) (fun k hk => (run.1.2.2 k hk).1.2.2.2.2)
  have proj (i : Fin 2) : lsrDot (X i) y = lsrDot (X i) z := by
    have q := hz.2 i (mem_univ _)
    rwa [lsrDotSub,sub_eq_zero] at q
  have zero : lsrFit X (P.b 0) = 0 := by rw [clean.1,lsrZeroFit]
  let c := lsrCC X y P 0
  have ce (i) : c i = lsrDot (X i) z := by unfold c lsrCC lsrCorr;rw [zero,sub_zero,proj]
  have init : lsrInitial c (P.C 0) (P.A 0) := (clean.2.2 0 (by omega)).1.1
  have face : lsrFace (lsrFlip X (lsrSigns c)) (P.A 0) (P.g 0) := (clean.2.2 0 (by omega)).1.2
  have big : c 0 > |c 1| := by rw [ce,ce];exact gt
  have dir := (firstOne hx init face big).2.2.2
  have step : v = lsrRay 0 (P.t 0) (X 0) := by
    have s := fitStep clean (k:=0) (by omega)
    unfold c at dir
    rw [zero,dir] at s
    exact s
  have formula (i) : lsrDot (X i) (z-v) = c i-P.t 0 * lsrDot (X i) (X 0) := by
    rw [step,lsrChg,sub_zero,ce]
  have bisect : lsrDot (X 0) (z-v) = lsrDot (X 1) (z-v) := by
    rw [formula,formula]
    exact twinHit hx init face (clean.2.2 0 (by omega)).2.2.1 big ((formula 1) ▸ pos)
  have same (i) : lsrCC X y P 1 i = lsrDot (X 1) (z-v) := by
    change lsrDot (X i) (y-v) = _
    rw [lsrDotSub,proj,← lsrDotSub]
    fin_cases i
    · exact bisect
    · rfl
  obtain ⟨⟨h1,g⟩,_⟩ := clean.2.2 1 (by omega)
  have sm : lsrSup (lsrCC X y P 1) (P.C 1) := h1.2.1
  have act : P.A 1 = univ := by
    obtain ⟨j,hj⟩ := sm.2
    rw [same] at hj
    rw [show P.A 1 = lsrActive (lsrCC X y P 1) (P.C 1) from h1.2.2]
    ext i
    simp [lsrActive,same,hj]
  have flip : lsrFlip X (lsrSigns (lsrCC X y P 1)) = X := by
    change 0 < lsrDot (X 1) (z-v) at pos
    funext j i
    simp [lsrFlip,lsrSigns,same,lsrSign,lsrScale,pos,not_lt.mpr pos.le]
  change lsrFace (lsrFlip X (lsrSigns (lsrCC X y P 1))) (P.A 1) (P.g 1) at g
  rw [flip,act] at g
  have final : w = z := by
    have ols := clean.2.1
    rw [len] at ols
    refine lsrSpanUnique (show lsrSpans X univ w from ⟨_,rfl⟩) hz.1 ?_
    intro j _
    have u := ols j
    change lsrDot (X j) (y-w) = 0 at u
    rw [lsrDotSub,proj,sub_eq_zero] at u
    exact u.symm
  refine ⟨zero,by simpa [lsrRay] using step,bisect,_,lsrUnit g,
    (lsrEqual g (mem_univ 0)).trans (lsrEqual g (mem_univ 1)).symm,?_, final⟩
  have e := fitStep clean (k:=1) (by omega)
  rw [lsrStepDir,flip,act] at e
  exact e

-- A centered six-observation example. The unsigned Gram matrix is
-- [[1,-1/2,0],[-1/2,1,-3/4],[0,-3/4,1]]. Its full face can have
-- a negative weight after the third column changes sign.
noncomputable def gx := lsrThreeX
noncomputable def fullW : lsrV 3 := ![7,12,10]
noncomputable def ordB : lsrV 3 := ![9,13,10]
noncomputable def ordY := lsrFit gx ordB
noncomputable def tPair : lsrA 3 := {0,1}
noncomputable def pairW : lsrV 3 := ![2,2,0]
noncomputable def soloW : lsrV 3 := ![1,0,0]
noncomputable def oneVec : lsrV 3 := ![1,1,0]

theorem gram3 (j i : Fin 3) : lsrDot (gx j) (gx i) =
    (![![1,-1/2,0],![-1/2,1,-3/4],![0,-3/4,1]] : Fin 3 → Fin 3 → ℝ) j i := by
  fin_cases j <;> fin_cases i <;>
    norm_num [gx,lsrDot,lsrThreeX,lsrTwoX,Fin.sum_univ_succ]

theorem three_prod (b : lsrV 3) (i : Fin 3) : lsrDot (gx i) (lsrFit gx b) =
    ![b 0-b 1/2,-(b 0)/2+b 1-3*b 2/4,b 2-3*b 1/4] i := by
  rw [lsrDotComm,lsrFit,lsrDotMix]
  fin_cases i <;> simp [Fin.sum_univ_succ,gram3] <;> ring

theorem three_corr (b p : lsrV 3) (i : Fin 3) :
    lsrCorr gx (lsrFit gx b - lsrFit gx p) i =
    ![b 0-b 1/2,-(b 0)/2+b 1-3*b 2/4,b 2-3*b 1/4] i -
    ![p 0-p 1/2,-(p 0)/2+p 1-3*p 2/4,p 2-3*p 1/4] i := by
  rw [lsrCorr,lsrDotSub,three_prod,three_prod]

theorem ordCenter : lsrCen ordY := by
  norm_num [ordY,lsrCen,lsrFit,lsrMix,gx,lsrThreeX,lsrTwoX,Fin.sum_univ_succ,ordB]

theorem fullFace : lsrFace gx univ fullW := by
  refine ⟨univ_nonempty,?_⟩
  intro j _
  change lsrDot (gx j) (lsrFit gx fullW) = 1
  rw [three_prod]
  fin_cases j <;> norm_num [fullW]

theorem twoFace : lsrFace gx tPair pairW := by
  refine ⟨⟨0,by simp [tPair]⟩,?_⟩
  intro j hj
  rw [lsrDotComm,lsrDotMix]
  fin_cases j <;> norm_num [tPair] at hj <;> norm_num [gram3,pairW,tPair]

theorem singleFace : lsrFace gx {0} soloW := by
  refine ⟨singleton_nonempty _,?_⟩
  intro j hj
  have e := mem_singleton.mp hj
  rw [e,lsrDotComm,lsrDotMix,sum_singleton,gram3]
  norm_num [soloW]

theorem soloGauge : lsrGauge {0} soloW = 1 := by norm_num [lsrGauge,soloW]
theorem twoGauge : lsrGauge tPair pairW = 1/2 := by
  have s : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [lsrGauge,tPair,pairW,s]

theorem plainFlip {c : lsrV 3} (hc : ∀ i, 0 < c i) : lsrFlip gx (lsrSigns c) = gx := by
  funext j i
  simp [lsrFlip,lsrScale,lsrSigns,lsrSign,hc,not_lt.mpr (hc j).le]

theorem oneStep {c : lsrV 3} (hc : 0 < c 0) :
    lsrD (lsrSigns c) {0} soloW = soloW := by
  funext i
  fin_cases i <;> simp only [lsrD,lsrW,soloGauge] <;>
    norm_num [lsrScale,lsrSigns,lsrSign,soloW,hc,not_lt.mpr hc.le]

theorem twoStep {c : lsrV 3} (h0 : 0 < c 0) (h1 : 0 < c 1) :
    lsrD (lsrSigns c) tPair pairW = oneVec := by
  funext i
  fin_cases i <;> simp only [lsrD,lsrW,twoGauge] <;>
    norm_num [lsrScale,lsrSigns,lsrSign,pairW,tPair,oneVec,h0,h1,not_lt.mpr h0.le,not_lt.mpr h1.le]

theorem fullStep {c : lsrV 3} (hc : ∀ i, 0 < c i) :
    lsrD (lsrSigns c) univ fullW = lsrScale (lsrGauge univ fullW) fullW := by
  funext i
  simp [lsrD,lsrSigns,lsrSign,hc,not_lt.mpr (hc i).le,lsrW]

noncomputable def oc0 : lsrV 3 := ![5/2,1,1/4]
noncomputable def oc1 : lsrV 3 := ![3/2,3/2,1/4]
noncomputable def oc2 : lsrV 3 := ![1,1,1]
noncomputable def sc1 : lsrV 3 := ![1/5,1/5,1/5]

theorem finalNext (c g : lsrV m) (X : lsrX n m) (C : ℝ) :
    lsrNext X c univ C g (C / lsrGauge univ g) := by
  exact Or.inr ⟨fun i _ h => h.1 (mem_univ _),rfl⟩

theorem oneSlope (j : Fin 3) :
    lsrDot (gx j) (lsrStepDir gx oc0 {0} soloW) = ![1,-1/2,0] j := by
  rw [lsrStepDir,←lsrFitD,oneStep (by norm_num [oc0] : 0 < oc0 0),three_prod]
  fin_cases j <;> norm_num [soloW]

theorem twoSlope {c : lsrV 3} (h0 : 0 < c 0) (h1 : 0 < c 1) (j : Fin 3) :
    lsrDot (gx j) (lsrStepDir gx c tPair pairW) = ![1/2,1/2,-3/4] j := by
  rw [lsrStepDir,←lsrFitD,twoStep h0 h1,three_prod]
  fin_cases j <;> norm_num [oneVec]

theorem singleNext : lsrNext gx oc0 {0} (5/2) soloW 1 := by
  refine Or.inl ⟨⟨1,by decide,one_pos,1,abs_one,?_⟩,?_⟩
  · simp only [oneSlope]; norm_num [soloGauge,oc0]
  rintro j t ⟨nj,gt,s,unit,_,eq⟩
  rw [eq]
  rcases (abs_eq one_pos.le).mp unit with rfl | rfl <;> fin_cases j <;>
    norm_num at nj <;> simp only [oneSlope] <;> norm_num [soloGauge,oc0]

theorem pairNext : lsrNext gx oc1 tPair (3/2) pairW 1 := by
  have eq := twoSlope (by norm_num [oc1] : 0 < oc1 0) (by norm_num [oc1] : 0 < oc1 1)
  refine Or.inl ⟨⟨2,by simp [tPair],one_pos,1,abs_one,?_⟩,?_⟩
  · simp only [eq]; norm_num [twoGauge,oc1]
  rintro j t ⟨nj,gt,s,unit,_,e⟩
  rcases (abs_eq one_pos.le).mp unit with rfl|rfl <;> fin_cases j <;>
    norm_num [tPair] at nj <;> simp only [eq] at e <;> norm_num [twoGauge,oc1] at e <;> linarith

theorem dropNext : lsrNext gx lsrThreeC tPair 1 pairW (8/5) := by
  have eq := twoSlope (by norm_num [lsrThreeC] : 0 < lsrThreeC 0)
    (by norm_num [lsrThreeC] : 0 < lsrThreeC 1)
  refine Or.inl ⟨⟨2,by simp [tPair],by norm_num,1,abs_one,?_⟩,?_⟩
  · simp only [eq]; norm_num [twoGauge,lsrThreeC]
  rintro j t ⟨nj,gt,s,unit,_,e⟩
  rcases (abs_eq one_pos.le).mp unit with rfl|rfl <;> fin_cases j <;>
    norm_num [tPair] at nj <;> simp only [eq] at e <;> norm_num [twoGauge,lsrThreeC] at e <;> linarith

theorem endInfo {P : lsrTrack n m} (i : Fin m) (h : lsrOLS X y (P.b P.L))
    (a : P.A P.L = univ) :
    ∃ M, lsrSup (lsrCC X y P P.L) M ∧ P.A P.L = lsrActive (lsrCC X y P P.L) M := by
  have eq (i) : lsrCC X y P P.L i = 0 := h i
  exact ⟨0,⟨fun j => by rw [eq];simp,i,by rw [eq];simp⟩,by ext j;simp [a,lsrActive,eq]⟩

theorem initialInfo {P : lsrTrack n m} {k : ℕ} {c : lsrV m}
    (eq : lsrCC X y P k = c) (hc : lsrInitial c (P.C k) (P.A k)) :
    ∃ M, lsrSup (lsrCC X y P k) M ∧ P.A k = lsrActive (lsrCC X y P k) M :=
  ⟨P.C k,eq.symm ▸ hc.2⟩

theorem trackStep {mode : lsrMode} {P : lsrTrack n m} {k : ℕ} {c : lsrV m}
    (hm : mode ≠ lsrMode.lasso)
    (eq : lsrCC X y P k = c) (hc : lsrInitial c (P.C k) (P.A k))
    (face : lsrFace (lsrFlip X (lsrSigns c)) (P.B k) (P.g k))
    (ht : 0 < P.t k)
    (jump : P.b (k+1) = lsrRay (P.b k) (P.t k) (lsrD (lsrSigns c) (P.B k) (P.g k)))
    (next : lsrNext X c (P.B k) (P.C k) (P.g k) (P.t k))
    (atEnd : ∃ M, lsrSup (lsrCC X y P (k+1)) M ∧ P.A (k+1) = lsrActive (lsrCC X y P (k+1)) M)
    (choice : if mode = lsrMode.stage then
       ∃ g p, lsrFace (lsrFlip X (lsrSigns c)) (P.A k) g ∧
         lsrHat (lsrFlip X (lsrSigns c)) (P.A k) (P.B k) g p
      else P.B k = P.A k) :
    lsrChoose mode X y P k ∧ lsrTransition mode X y P k := by
  subst c
  exact ⟨⟨hc.1,hc.2.1,hc.2.2.le,face,choice⟩,ht,jump,P.t k,next,
    Or.inl ⟨rfl,fun h => (hm h).elim,atEnd⟩⟩

noncomputable def midB : lsrV 3 := ![2,1,0]

noncomputable def W : lsrTrack 6 3 :=
  ⟨3,fun k => if k=0 then 0 else if k=1 then soloW else if k=2 then midB else ordB,
    fun k => if k=0 then {0} else if k=1 then tPair else univ,
    fun k => if k=0 then {0} else if k=1 then tPair else univ,
    fun k => if k=0 then 5/2 else if k=1 then 3/2 else 1,
    fun k => if k=0 then soloW else if k=1 then pairW else fullW,
    fun k => if k < 2 then 1 else 1 / lsrGauge univ fullW⟩

theorem w0 : lsrCC gx ordY W 0 = oc0 := by
  funext i
  rw [lsrCC,ordY,three_corr]
  fin_cases i <;> norm_num [W,ordB,oc0]

theorem w1 : lsrCC gx ordY W 1 = oc1 := by
  funext i
  rw [lsrCC,ordY,three_corr]
  fin_cases i <;> norm_num [W,ordB,oc1,soloW]

theorem w2 : lsrCC gx ordY W 2 = oc2 := by
  funext i
  rw [lsrCC,ordY,three_corr]
  fin_cases i <;> norm_num [W,ordB,oc2,midB]

theorem w3 : lsrOLS gx ordY (W.b W.L) := by
  intro j
  change lsrCorr gx (lsrFit gx ordB - lsrFit gx ordB) j = 0
  rw [sub_self]
  simp [lsrCorr,lsrDot]

theorem i0 : lsrInitial oc0 (5/2) {0} :=
  ⟨by norm_num,⟨fun j => by fin_cases j <;> norm_num [oc0],0,by norm_num [oc0]⟩,
    by ext j; fin_cases j <;> norm_num [lsrActive,oc0]⟩

theorem i1 : lsrInitial oc1 (3/2) tPair :=
  ⟨by norm_num,⟨fun j => by fin_cases j <;> norm_num [oc1],0,by norm_num [oc1]⟩,
    by ext j; fin_cases j <;> norm_num [lsrActive,oc1,tPair]⟩

theorem i2 : lsrInitial oc2 1 univ :=
  ⟨one_pos,⟨fun j => by fin_cases j <;> norm_num [oc2],0,by norm_num [oc2]⟩,
    by ext j; simp only [lsrActive,mem_filter,mem_univ]; fin_cases j <;> norm_num [oc2]⟩

theorem ordinaryRun : lsrRun lsrMode.ordinary gx ordY W := by
  have h0 : ∀ i, 0 < oc0 i := by intro i; fin_cases i <;> norm_num [oc0]
  have h1 : ∀ i, 0 < oc1 i := by intro i; fin_cases i <;> norm_num [oc1]
  have h2 : ∀ i, 0 < oc2 i := by intro i; fin_cases i <;> norm_num [oc2]
  have gap := lsrGaugePos fullFace
  refine ⟨⟨rfl,initialInfo w0 i0,?_⟩,w3⟩
  intro k hk
  change k < 3 at hk
  interval_cases k
  · refine trackStep (by decide) w0 i0 ?_ one_pos ?_ singleNext (initialInfo w1 i1) (by simp [W])
    · rw [plainFlip h0]
      exact singleFace
    · change soloW = lsrRay 0 1 (lsrD (lsrSigns oc0) {0} soloW)
      rw [oneStep (h0 0)]
      ext i; simp [lsrRay,lsrScale]
  · refine trackStep (by decide) w1 i1 ?_ one_pos ?_ pairNext (initialInfo w2 i2) (by simp [W])
    · rw [plainFlip h1]
      exact twoFace
    · change midB = lsrRay soloW 1 (lsrD (lsrSigns oc1) tPair pairW)
      rw [twoStep (h1 0) (h1 1)]
      ext i; fin_cases i <;> norm_num [lsrRay,lsrScale,midB,soloW,oneVec]
  · refine trackStep (by decide) w2 i2 ?_ (div_pos one_pos gap) ?_
      (finalNext oc2 fullW gx 1) (endInfo 0 w3 rfl) (by simp [W])
    · rw [plainFlip h2]
      exact fullFace
    · change ordB = lsrRay midB (1 / lsrGauge univ fullW) (lsrD (lsrSigns oc2) univ fullW)
      rw [fullStep h2]
      funext i
      simp only [lsrRay,lsrScale,Pi.add_apply,←mul_assoc,div_mul_cancel₀ _ gap.ne']
      fin_cases i <;> norm_num [ordB,midB,fullW]

-- Projection on the first two variables has coordinates (4,3,0).
-- By contrast the second step stops at (2,1,0) once the third variable ties.
noncomputable def projB : lsrV 3 := ![4,3,0]

theorem hasProjection : lsrProj gx (W.A 1) ordY (lsrFit gx projB) := by
  change lsrProj gx tPair ordY (lsrFit gx projB)
  refine ⟨⟨projB,?_⟩,?_⟩
  · funext i
    norm_num [lsrFit,lsrMix,projB,Fin.sum_univ_succ,tPair]
  · intro j hj
    rw [lsrDotSub,ordY,three_prod,three_prod]
    fin_cases j <;> norm_num [tPair] at hj <;> norm_num [ordB,projB]

theorem offProjection : lsrFit gx (W.b 2) ≠ lsrFit gx projB := by
  intro eq
  have h := lsrThreeFull.2.2 univ midB projB eq 0 (mem_univ _)
  norm_num [midB,projB] at h

-- Optimality by the polar cone inequalities and complementarity.
theorem coneProjection {A B : lsrA m} {p g : lsrV m}
    (nn : ∀ j ∈ A, 0 ≤ p j) (supp : B = A.filter (fun j => 0 < p j))
    (polar : ∀ j ∈ A, lsrDot (X j) (lsrDir X A g - lsrMix X A p) ≤ 0)
    (zero : ∀ j ∈ A, p j * lsrDot (X j) (lsrDir X A g - lsrMix X A p) = 0) :
    lsrHat X A B g p := by
  let u := lsrDir X A g
  let v := lsrMix X A p
  refine ⟨nn,supp,⟨p,nn,rfl⟩,?_⟩
  rintro z ⟨q,hq,eq⟩
  have h0 : lsrDot v (u-v) = 0 := (lsrDotMix X A p _).trans (sum_eq_zero zero)
  have h1 : lsrDot z (u-v) ≤ 0 := by
    rw [eq,lsrDotMix]
    exact sum_nonpos (fun j hj => mul_nonpos_of_nonneg_of_nonpos (hq j hj) (polar j hj))
  have h2 : lsrDot (u-v) (z-v) ≤ 0 := by
    rw [lsrDotComm,lsrDotSubL,h0,sub_zero]
    exact h1
  change lsrLoss (u-v) ≤ lsrLoss (u-z)
  rw [show u-z = u-v-(z-v) by abel,lsrLossEq (u-v) (z-v)]
  linarith [lsrZero (z-v)]

theorem fullHat : lsrHat gx univ univ fullW (lsrW univ fullW) := by
  have pos (i : Fin 3) : 0 < lsrW univ fullW i := by
    apply mul_pos (lsrGaugePos fullFace)
    fin_cases i <;> norm_num [fullW]
  refine ⟨fun i _ => (pos i).le,by ext j; simp [pos],⟨_,fun i _ => (pos i).le,rfl⟩,?_⟩
  intro z _
  rw [lsrDir,sub_self]
  exact le_trans (by simp [lsrLoss,lsrDot] : lsrLoss (0 : lsrV 6) ≤ 0) (lsrZero _)

noncomputable def signedX := lsrFlip gx (lsrSigns lsrThreeC)

theorem signedGram (i j : Fin 3) : lsrDot (signedX i) (signedX j) =
    (![![1,-1/2,0],![-1/2,1,3/4],![0,3/4,1]] : Fin 3 → Fin 3 → ℝ) i j := by
  rw [signedX,lsrFlip,lsrDotScale,lsrFlip,lsrDotScaleR,gram3]
  fin_cases i <;> fin_cases j <;> norm_num [lsrThreeC,lsrSigns,lsrSign]

theorem signedFace : lsrFace signedX univ lsrThreeQ := by
  refine ⟨univ_nonempty,?_⟩
  intro j _
  rw [lsrDotComm,lsrDotMix]
  fin_cases j <;> norm_num [Fin.sum_univ_succ,signedGram,lsrThreeQ]

theorem signedPair : lsrFace signedX tPair pairW := by
  refine ⟨⟨0,by simp [tPair]⟩,?_⟩
  intro j hj
  rw [lsrDotComm,lsrDotMix]
  fin_cases j <;> norm_num [tPair] at hj <;> norm_num [signedGram,pairW,tPair]

theorem signedCombo (j : Fin 3) :
    lsrDot (signedX j) (lsrMix signedX univ pairW) = ![1,1,3/2] j := by
  rw [lsrDotComm,lsrDotMix]
  fin_cases j <;> norm_num [signedGram,pairW,Fin.sum_univ_succ]

noncomputable def gapS := lsrGauge univ lsrThreeQ

theorem gapPos : 0 < gapS := lsrGaugePos signedFace

theorem signedHat : lsrHat signedX univ tPair lsrThreeQ (lsrScale gapS pairW) := by
  have eq (i : Fin 3) :
      lsrDot (signedX i) (lsrDir signedX univ lsrThreeQ -
          lsrMix signedX univ (lsrScale gapS pairW)) =
        gapS - gapS * ![1,1,3/2] i := by
    rw [lsrDotSub,lsrEqual signedFace (mem_univ _),lsrMixScale,lsrDotScaleR,signedCombo]
    rfl
  apply coneProjection
  · intro i _
    apply mul_nonneg gapPos.le
    fin_cases i <;> norm_num [pairW]
  · ext i
    rw [mem_filter]
    fin_cases i <;> norm_num [tPair,pairW,lsrScale,gapPos]
  · intro j _
    rw [eq]
    fin_cases j <;> norm_num <;> linarith [gapPos]
  · intro j _
    rw [eq]
    fin_cases j <;> norm_num [lsrScale,pairW]

theorem initSigned : lsrInitial lsrThreeC 1 univ :=
  ⟨one_pos,⟨fun j => by fin_cases j <;> norm_num [lsrThreeC],0,by norm_num [lsrThreeC]⟩,
    by ext j; rw [lsrActive,mem_filter]; fin_cases j <;> norm_num [lsrThreeC]⟩

theorem dSigned :
    lsrD (lsrSigns lsrThreeC) univ lsrThreeQ = lsrScale gapS lsrThreeB := by
  funext i
  fin_cases i <;> norm_num [lsrD,lsrW,lsrScale,lsrSigns,lsrSign,lsrThreeC,lsrThreeQ,lsrThreeB,gapS]

noncomputable def direct : lsrTrack 6 3 := lsrOneJump lsrThreeB lsrThreeQ (1/gapS)

theorem directRun : lsrRun lsrMode.ordinary gx lsrThreeY direct := by
  have hc : lsrCorr gx (lsrThreeY-lsrFit gx 0) = lsrThreeC := lsrThreeCorr
  refine lsrJump lsrThreeFull rfl (div_pos one_pos gapPos) ?_ rfl ?_
  · unfold lsrAt
    rw [hc]
    exact ⟨initSigned,signedFace⟩
  · rw [lsrZeroFit,sub_zero] at hc
    rw [hc,dSigned]
    ext i
    simp [lsrRay,lsrScale,←mul_assoc,inv_mul_cancel₀ gapPos.ne']

noncomputable def turnB : lsrV 3 := ![8/5,8/5,0]

noncomputable def bent : lsrTrack 6 3 :=
  ⟨2,fun k => if k=0 then 0 else if k=1 then turnB else lsrThreeB,fun _ => univ,
    fun k => if k=0 then tPair else univ,
    fun k => if k=0 then 1 else 1/5,fun k => if k=0 then pairW else fullW,
    fun k => if k=0 then 8/5 else (1/5) / lsrGauge univ fullW⟩

theorem b0 : lsrCC gx lsrThreeY bent 0 = lsrThreeC := lsrThreeCorr

theorem b1 : lsrCC gx lsrThreeY bent 1 = sc1 := by
  change lsrCorr gx (lsrFit gx lsrThreeB - lsrFit gx turnB) = sc1
  ext i
  rw [three_corr]
  fin_cases i <;> norm_num [turnB,lsrThreeB,sc1]

theorem b2 : lsrOLS gx lsrThreeY (bent.b bent.L) := by
  intro j
  change lsrCorr gx (lsrFit gx lsrThreeB - lsrFit gx lsrThreeB) j = 0
  rw [sub_self]
  simp [lsrCorr,lsrDot]

theorem atTurn : lsrInitial sc1 (1/5) univ :=
  ⟨by norm_num,⟨fun j => by fin_cases j <;> norm_num [sc1],0,by norm_num [sc1]⟩,
    by ext j; rw [lsrActive,mem_filter]; fin_cases j <;> norm_num [sc1]⟩

theorem bentRun : lsrRun lsrMode.stage gx lsrThreeY bent := by
  have h1 : ∀ i, 0 < sc1 i := by intro i; fin_cases i <;> norm_num [sc1]
  have gap := lsrGaugePos fullFace
  refine ⟨⟨rfl,initialInfo b0 initSigned,?_⟩,b2⟩
  intro k hk
  change k < 2 at hk
  interval_cases k
  · refine trackStep (by decide) b0 initSigned signedPair (by norm_num [bent]) ?_
      dropNext (initialInfo b1 atTurn) ?_
    · change turnB = lsrRay 0 (8/5) (lsrD (lsrSigns lsrThreeC) tPair pairW)
      rw [twoStep (by norm_num [lsrThreeC] : 0 < lsrThreeC 0) (by norm_num [lsrThreeC])]
      ext i
      fin_cases i <;> norm_num [lsrRay,lsrScale,turnB,oneVec]
    · rw [if_pos rfl]
      exact ⟨_,_,signedFace,signedHat⟩
  · refine trackStep (by decide) b1 atTurn ?_ (div_pos (by norm_num : 0 < (1:ℝ)/5) gap) ?_
      (finalNext sc1 fullW gx (1/5)) (endInfo 0 b2 rfl) ?_
    · rw [plainFlip h1]
      exact fullFace
    · change lsrThreeB = lsrRay turnB ((1/5) / lsrGauge univ fullW)
        (lsrD (lsrSigns sc1) univ fullW)
      rw [fullStep h1]
      funext i
      simp only [lsrRay,lsrScale,Pi.add_apply,←mul_assoc,div_mul_cancel₀ _ gap.ne']
      fin_cases i <;> norm_num [lsrThreeB,turnB,fullW]
    · rw [if_pos rfl,plainFlip h1]
      exact ⟨_,_,fullFace,fullHat⟩

-- In undirected coordinates ordinary LARS stays on (3t,4t,2t).
-- The projected direction first reaches (8/5,8/5,0).
theorem distinct : ¬ lsrSamePath gx lsrThreeY direct bent := by
  intro eq
  have along : lsrAlong gx lsrThreeY bent turnB := by
    refine Or.inr ⟨1,by decide,0,⟨le_rfl,?_⟩,?_⟩
    · exact ((bentRun.1.2.2 1 (by decide)).2.1).le
    · change turnB = lsrRay turnB 0 _
      ext i
      simp [lsrRay,lsrScale]
  rcases (eq _).mpr along with e | ⟨k,hk,t,_,e⟩
  · change turnB = lsrThreeB at e
    have h := congrFun e 2
    norm_num [lsrThreeB,turnB] at h
  change k < 1 at hk
  obtain rfl : k = 0 := by omega
  have ec : lsrCC gx lsrThreeY direct 0 = lsrThreeC := lsrThreeCorr
  rw [lsrDrift,ec] at e
  change turnB = lsrRay 0 t (lsrD (lsrSigns lsrThreeC) univ lsrThreeQ) at e
  rw [dSigned] at e
  have e0 := congrFun e 0
  have e2 := congrFun e 2
  norm_num [lsrRay,lsrScale,lsrThreeB,turnB,←mul_assoc] at e0 e2
  rcases e2 with rfl | h
  · norm_num at e0
  · exact gapPos.ne' h

theorem prove_claim_26 : Audit.A3271.claim_26 := by
  refine ⟨fun _ _ _ _ _ hx _ hz hr hl gt pos => two_steps hx hz hr hl gt pos,?_,
    Audit.A3271.prove_claim_41,?_⟩
  · exact ⟨6,3,gx,ordY,W,by decide,lsrThreeFull,ordCenter,ordinaryRun,by decide,
      by norm_num [W,tPair],_,hasProjection,offProjection⟩
  · exact ⟨6,3,gx,lsrThreeY,direct,bent,by decide,lsrThreeFull,lsrThreeCen,
      directRun,bentRun,distinct⟩

end Sub.S7685
