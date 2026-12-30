import Audit.A4038
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11286

open Audit.A4038 Finset
open scoped Classical
variable {n m : ℕ} {X : lsrX n m} {y z : lsrV n} {P : lsrTrack n m}
  {k i : ℕ} {A : lsrA m} {C : ℝ} {b g c : lsrV m}
lemma pcSigned {a C s : ℝ} (ha : |a| ≤ C) (hs : |s| = 1) : s*a ≤ C :=
  (le_abs_self _).trans (by rw [abs_mul,hs,one_mul];exact ha)


lemma pcStart (hr : lsrRun .ordinary X y P) (hk : k < P.L) :
    lsrInitial (lsrCC X y P k) (P.C k) (P.A k) ∧ P.B k = P.A k ∧
    lsrFace (lsrFlip X (lsrSigns (lsrCC X y P k))) (P.A k) (P.g k) ∧
    lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) (P.t k) := by
  obtain ⟨⟨hc,hs,_,hb,he⟩,_,_,γ,hg,hγ⟩ := hr.1.2.2 k hk
  have ha : ∃ M, lsrSup (lsrCC X y P k) M ∧ P.A k = lsrActive (lsrCC X y P k) M := by
    cases k with
    | zero => exact hr.1.2.1
    | succ l =>
      obtain ⟨_,_,h|h⟩ := (hr.1.2.2 l (Nat.lt_of_succ_lt hk)).2.2.2
      · exact h.2.2
      · cases h.1
  obtain ⟨M,hm,ha⟩ := ha
  simp only [ite_false,reduceCtorEq] at he
  rcases hγ with ⟨hγ,_⟩|⟨hγ,_⟩
  · rw [he] at hb hg
    exact ⟨⟨hc,hs,(lsrSupUnique hm hs) ▸ ha⟩,he,hb,hγ.symm ▸ hg⟩
  · cases hγ

lemma pcEnd {t : ℝ} {c' : lsrV m}
    (hc : lsrInitial c C A) (hn : lsrNext X c A C g t)
    (hb : lsrFace (lsrFlip X (lsrSigns c)) A g) (ht : 0 < t)
    (he : ∀ j, c' j = c j - t*lsrDot (X j) (lsrStepDir X c A g)) :
    let D := C - t*lsrGauge A g
    0 ≤ D ∧ lsrSup c' D ∧ (∀ j ∈ A, lsrSign (c j)*c' j = D) ∧
      (0 < D → A.card < (lsrActive c' D).card) := by
  intro D
  have hOut (j : Fin m) (hj : j ∉ A) : |c' j| ≤ D := by
    let b := lsrDot (X j) (lsrStepDir X c A g)
    let a := lsrGauge A g
    have hlt : |c j| < C := lt_of_le_of_ne (hc.2.1.1 j) (by
      intro h
      apply hj
      rw [hc.2.2]; exact mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨s,hs,heq⟩ := lsrSignedAbs (c' j)
    have hl := (pcSigned (a:=c j) le_rfl hs).trans_lt hlt
    rw [←heq,he]
    change s*(c j-t*b) ≤ C-t*a
    by_contra! hr
    have hp : 0 < a-s*b := by
      by_contra! h
      nlinarith only [hl,hr,mul_nonpos_of_nonneg_of_nonpos ht.le h]
    have hh : lsrHit X c A C g j ((C-s*c j)/(a-s*b)) :=
      ⟨hj,div_pos (sub_pos.mpr hl) hp,s,hs,hp.ne',rfl⟩
    rcases hn with ⟨_,h⟩|⟨h,_⟩
    · linarith [(le_div_iff₀ hp).mp (h _ _ hh)]
    · exact h j _ hh
  have hD : 0 ≤ D := by
    rcases hn with ⟨⟨j,hj⟩,_⟩|⟨_,heq⟩
    · exact (abs_nonneg _).trans (hOut _ hj.1)
    · have hp := lsrGaugePos hb
      unfold D
      rw [heq,div_mul_cancel₀ _ hp.ne',sub_self]
  have hi (j) (hj : j ∈ A) : lsrSign (c j)*c' j = D := by
    have eq := lsrEqual hb hj
    have h := hj
    rw [hc.2.2] at h
    change lsrDot (lsrScale (lsrSign (c j)) (X j)) (lsrStepDir X c A g) = _ at eq
    rw [lsrDotScale] at eq
    rw [he,mul_sub,rrSignDot,mul_left_comm (lsrSign (c j)) t,eq,(mem_filter.mp h).2]
  have hA (j) (hj : j ∈ A) : |c' j| = D := by
    have h := congrArg abs (hi j hj)
    rw [abs_mul,abs_of_nonneg hD,show |lsrSign (c j)| = 1 from lsrFaceSign hb hj,one_mul] at h
    exact h
  obtain ⟨i,hi'⟩ := hb.ne
  refine ⟨hD,⟨fun j => ?_,i,hA i hi'⟩,hi,?_⟩
  · by_cases h : j ∈ A
    · exact (hA _ h).le
    · exact hOut _ h
  intro hp
  rcases hn with ⟨⟨j,hj,_,s,hs,ne,ht'⟩,_⟩|⟨_,heq⟩
  · have hz := (eq_div_iff ne).mp ht'
    have h : s*c' j = D := by rw [he]; unfold D; linarith
    have hh : |c' j| = D := by simpa [abs_mul,hs,abs_of_nonneg hD] using congrArg abs h
    exact Finset.card_lt_card ⟨fun l hl => mem_filter.mpr ⟨mem_univ _,hA l hl⟩,
      fun hsub => hj (hsub (mem_filter.mpr ⟨mem_univ _,hh⟩))⟩
  · unfold D at hp
    rw [heq,div_mul_cancel₀ _ (lsrGaugePos hb).ne',sub_self] at hp
    exact (lt_irrefl _ hp).elim


lemma fStep (hr : lsrRun .ordinary X y P) (hi : i+1 < P.L) :
    (P.A i).card < (P.A (i+1)).card ∧
    ∀ j ∈ P.A i, lsrSign (lsrCC X y P i j) * lsrCC X y P (i+1) j = P.C (i+1) := by
  have h0 : i < P.L := by omega
  obtain ⟨hc,he,hb,hn⟩ := pcStart hr h0
  obtain ⟨ht,heq,_⟩ := (hr.1.2.2 i h0).2
  let c := lsrCC X y P i
  let c' := lsrCC X y P (i+1)
  have he' (j) : c' j = c j - P.t i * lsrDot (X j) (lsrStepDir X c (P.A i) (P.g i)) := by
    change lsrDot (X j) (y-lsrFit X (P.b (i+1))) = _
    rw [heq,lsrFitRay,lsrRay,sub_add_eq_sub_sub,lsrDotSub,lsrDotScaleR,lsrDrift,he,lsrFitD]
    rfl
  obtain ⟨hd,hsup,hact,hcard⟩ := pcEnd hc hn hb ht he'

  have hx := (pcStart hr hi).1
  have eq := lsrSupUnique hsup hx.2.1
  rw [eq] at hact hcard
  exact ⟨by rw [hx.2.2]; exact hcard hx.1,hact⟩

lemma fNonTerminal (hr : lsrRun .ordinary X y P) (hi : i+1 < P.L) (hz : lsrProj X (P.A i) y z) :
    lsrFit X (P.b (i+1)) ≠ z := by
  intro hh
  obtain ⟨j,hj⟩ := (pcStart hr (show i < P.L by omega)).2.2.1.ne
  have e := (fStep hr hi).2 j hj
  have q : lsrCC X y P (i+1) j = 0 := by
    unfold lsrCC
    rw [hh]
    exact hz.2 j hj
  rw [q,mul_zero] at e
  exact (pcStart hr hi).1.1.ne e

lemma fSingle (j : Fin m) (hx : lsrDesign X)
    (hc : 0 < c j) (h : lsrFace (lsrFlip X (lsrSigns c)) {j} g) :
    lsrStepDir X c {j} g = X j := by
  have es : lsrFlip X (lsrSigns c) j = X j := by
    ext i
    simp [lsrFlip,lsrSigns,lsrScale,lsrSign,hc,hc.not_gt]
  have vm : ∀ a, lsrMix (lsrFlip X (lsrSigns c)) {j} a = lsrScale (a j) (X j) := by
    intro a
    funext i
    simp only [lsrMix,sum_singleton,es,lsrScale]
  have hg := h.gram j (mem_singleton_self j)
  have hj := (hx.2.1 j).2
  unfold lsrLoss at hj
  rw [vm,es,lsrDotScaleR,hj,mul_one] at hg
  unfold lsrStepDir lsrDir
  rw [vm]
  funext i
  simp [lsrW,lsrScale,lsrGauge,hg]

lemma fMove (hr : lsrRun .ordinary X y P) (h : k < P.L) :
    lsrFit X (P.b (k+1)) = lsrRay (lsrFit X (P.b k)) (P.t k)
      (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) := by
  rw [(hr.1.2.2 k h).2.2.1,lsrFitRay,lsrDrift,(pcStart hr h).2.1,lsrFitD]
  rfl

lemma fProjEq (hz : lsrProj X univ y z) (v : lsrV n) (j : Fin m) :
    lsrDot (X j) (y-v) = lsrDot (X j) (z-v) := by
  have he := hz.2 j (mem_univ _)
  rw [lsrDotSub] at he
  rw [lsrDotSub,lsrDotSub,sub_eq_zero.mp he]

lemma fFinal (hz : lsrProj X univ y z) (ho : lsrOLS X y b) : lsrFit X b = z := by
  apply lsrSpanUnique ⟨b,rfl⟩ hz.1
  intro j _
  have e : lsrDot (X j) (y-lsrFit X b) = 0 := ho j
  have r := hz.2 j (mem_univ _)
  rw [lsrDotSub] at e r
  exact (sub_eq_zero.mp e).symm.trans (sub_eq_zero.mp r)

lemma fPlane {X : lsrX n 2} {P : lsrTrack n 2}
    (hx : lsrDesign X) (hz : lsrProj X univ y z)
    (hr : lsrRun .ordinary X y P) (hl : P.L = 2)
    (h0 : lsrDot (X 0) z > |lsrDot (X 1) z|)
    (h1 : lsrDot (X 1) (z-lsrFit X (P.b 1)) > 0) :
    let v := lsrFit X (P.b 1)
    let w := lsrFit X (P.b 2)
    lsrFit X (P.b 0) = 0 ∧ v = lsrScale (P.t 0) (X 0) ∧
    lsrDot (X 0) (z-v) = lsrDot (X 1) (z-v) ∧
    ∃ u, lsrLoss u = 1 ∧ lsrDot (X 0) u = lsrDot (X 1) u ∧
      w = lsrRay v (P.t 1) u ∧ w = z := by
  intro v w
  have k0 : 0 < P.L := by omega
  have k1 : 1 < P.L := by omega
  have hf : lsrFit X (P.b 0) = 0 := by
    rw [hr.1.1]
    funext i
    simp [lsrFit,lsrMix]
  have ec (j) : lsrCC X y P 0 j = lsrDot (X j) z := by
    change lsrDot (X j) (y-lsrFit X (P.b 0)) = _
    rw [fProjEq hz,hf,sub_zero]
  have hpos : 0 < lsrDot (X 0) z := (abs_nonneg _).trans_lt h0
  have hp : 0 < lsrCC X y P 0 0 := by rw [ec]; exact hpos
  obtain ⟨⟨_,hs,ha⟩,_,hg,_⟩ := pcStart hr k0
  have hc : P.C 0 = lsrDot (X 0) z := by
    apply lsrSupUnique hs
    refine ⟨?_,0,by rw [ec,abs_of_pos hpos]⟩
    intro j
    fin_cases j
    · rw [ec]; exact (abs_of_pos hpos).le
    · rw [ec]; exact h0.le
  have he : P.A 0 = {0} := by
    rw [ha,hc]
    ext j
    simp only [lsrActive,mem_filter,mem_univ,true_and,mem_singleton,ec]
    fin_cases j
    · exact iff_of_true (abs_of_pos hpos) rfl
    · exact iff_of_false h0.ne (by decide)
  rw [he] at hg
  have hm : v = lsrScale (P.t 0) (X 0) := by
    have r := fMove hr k0
    rw [he,fSingle _ hx hp hg,hf,lsrRay,zero_add,zero_add] at r
    exact r
  obtain ⟨hcard,hn⟩ := fStep hr (i:=0) k1
  have hall : P.A 1 = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [he,card_singleton] at hcard
    rw [card_univ,Fintype.card_fin]
    exact hcard
  have ha0 := hn 0 (by rw [he]; simp)
  have ha1 := (pcStart hr k1).1.2.2
  have cb (j) : lsrCC X y P 1 j = lsrDot (X j) (z-v) := fProjEq hz _ j
  have hc1 : 0 < lsrCC X y P 1 1 := (cb 1).symm ▸ h1
  have e1 : |lsrCC X y P 1 1| = P.C 1 := (mem_filter.mp (show (1:Fin 2) ∈
      lsrActive (lsrCC X y P 1) (P.C 1) by rw [← ha1,hall]; exact mem_univ _)).2
  rw [abs_of_pos hc1] at e1
  change lsrSign (lsrCC X y P 0 0) * lsrCC X y P 1 0 = P.C 1 at ha0
  rw [show lsrSign (lsrCC X y P 0 0) = 1 by simp [lsrSign,hp,hp.not_gt],one_mul] at ha0
  have e0 := ha0.trans e1.symm
  refine ⟨hf,hm,by rw [← cb,← cb,e0],lsrStepDir X (lsrCC X y P 1) (P.A 1) (P.g 1),?_,?_,fMove hr k1,?_⟩
  · exact lsrUnit (pcStart hr k1).2.2.1
  · have hp' (j : Fin 2) : 0 < lsrCC X y P 1 j := by
      fin_cases j
      · exact lt_of_lt_of_eq hc1 e0.symm
      · exact hc1
    have e (j : Fin 2) := lsrEqual (pcStart hr k1).2.2.1 (j:=j) (by rw [hall]; exact mem_univ _)
    have eq (j : Fin 2) : lsrFlip X (lsrSigns (lsrCC X y P 1)) j = X j := by
      ext i
      simp [lsrFlip,lsrScale,lsrSigns,lsrSign,hp' j,(hp' j).not_gt]
    have u := (e 0).trans (e 1).symm
    rw [eq 0,eq 1] at u
    exact u
  · have h := fFinal hz hr.2
    rw [hl] at h
    exact h

noncomputable def fSX := lsrFlip lsrThreeX (lsrSigns lsrThreeC)
def fB : lsrA 3 := {0,1}
noncomputable def fH : lsrV 3 := fun _ => 2
noncomputable def fG : lsrV 3 := fun j => if j.val = 0 then 7 else if j.val = 1 then 12 else 10
noncomputable def fMid : lsrV 3 := fun j => if j.val < 2 then 8/5 else 0
noncomputable def fCor : lsrV 3 := fun _ => 1/5
noncomputable def fSmall : ℝ := lsrGauge univ lsrThreeQ
noncomputable def fFinalG : ℝ := lsrGauge univ fG
noncomputable def fP : lsrTrack 6 3 := lsrOneJump lsrThreeB lsrThreeQ (1/fSmall)
noncomputable def fQ : lsrTrack 6 3 :=
  ⟨2,fun i => if i = 0 then 0 else if i = 1 then fMid else lsrThreeB,
    fun _ => univ,fun i => if i = 0 then fB else univ,fun i => if i = 0 then 1 else 1/5,
    fun i => if i = 0 then fH else fG,fun i => if i = 0 then 8/5 else (1/5)/fFinalG⟩

lemma fAct {m : ℕ} {c : lsrV m} {r : ℝ} (hp : 0 < m) (hh : ∀ i, |c i| = r) :
    lsrSup c r ∧ (univ : lsrA m) = lsrActive c r := by
  refine ⟨⟨fun j => (hh j).le,⟨0,hp⟩,hh _⟩,?_⟩
  ext j
  simp [lsrActive,hh]

lemma fIni : lsrSup lsrThreeC 1 ∧ (univ : lsrA 3) = lsrActive lsrThreeC 1 :=
  fAct (by decide) (by intro j; fin_cases j <;> norm_num [lsrThreeC])

lemma fSign (j : Fin 3) : lsrSigns lsrThreeC j = lsrThreeC j := by
  fin_cases j <;> norm_num [lsrSigns,lsrSign,lsrThreeC]

lemma fFullFace : lsrFace fSX univ lsrThreeQ := by
  refine ⟨univ_nonempty,?_⟩
  intro j _
  fin_cases j <;> norm_num [lsrDot,lsrMix,fSX,lsrFlip,lsrScale,fSign,lsrThreeQ,
    lsrThreeX,lsrTwoX,lsrThreeC,Fin.sum_univ_succ]

lemma fPairFace : lsrFace fSX fB fH := by
  refine ⟨⟨0,by decide⟩,?_⟩
  intro j hj
  fin_cases j
  · norm_num [fB,lsrDot,lsrMix,fSX,lsrFlip,lsrScale,fSign,fH,lsrThreeX,lsrTwoX,lsrThreeC,Fin.sum_univ_succ]
  · norm_num [fB,lsrDot,lsrMix,fSX,lsrFlip,lsrScale,fSign,fH,lsrThreeX,lsrTwoX,lsrThreeC,Fin.sum_univ_succ]
  · exact False.elim ((by decide : (2:Fin 3) ∉ fB) hj)

lemma fFinalFace : lsrFace lsrThreeX univ fG := by
  refine ⟨univ_nonempty,?_⟩
  intro j _
  fin_cases j <;> norm_num [lsrDot,lsrMix,fG,lsrThreeX,lsrTwoX,Fin.sum_univ_succ]

lemma fOrd : lsrRun .ordinary lsrThreeX lsrThreeY fP := by
  have h : 0 < fSmall := lsrGaugePos fFullFace
  apply lsrJump (y:=lsrThreeY) (b:=lsrThreeB) lsrThreeFull rfl (div_pos one_pos h) _ rfl
  · have corr := lsrThreeCorr
    rw [lsrZeroFit,sub_zero] at corr
    rw [corr]
    funext j
    have q : lsrThreeB j = lsrThreeC j * lsrThreeQ j := by
      fin_cases j <;> norm_num [lsrThreeB,lsrThreeC,lsrThreeQ]
    change lsrThreeB j = 0 + 1/fSmall * lsrD (lsrSigns lsrThreeC) univ lsrThreeQ j
    rw [q, lsrD, ite_eq_left (mem_univ _), fSign]
    change _ = 0 + 1/fSmall * (lsrThreeC j * (fSmall * lsrThreeQ j))
    rw [zero_add]
    field_simp
  · unfold lsrAt
    change lsrInitial _ _ _ ∧ _
    rw [lsrThreeCorr]
    exact ⟨⟨one_pos,fIni⟩,fFullFace⟩

lemma fProjection {u : lsrV n} {p : lsrV m}
    (hp : ∀ j ∈ A, 0 ≤ p j)
    (hr : ∀ j ∈ A, lsrDot (X j) (u - lsrMix X A p) ≤ 0 ∧
      p j * lsrDot (X j) (u - lsrMix X A p) = 0) :
    lsrConeMin X A u (lsrMix X A p) := by
  refine ⟨⟨p,hp,rfl⟩,?_⟩
  intro v hv
  let w := lsrMix X A p
  have e : lsrDot (u-w) (v-w) ≤ 0 := by
    obtain ⟨a,ha,rfl⟩ := hv
    rw [lsrDotComm,lsrDotSubL,lsrDotMix,show lsrDot w (u-w) = 0 by
      rw [show w = lsrMix X A p from rfl,lsrDotMix]
      exact sum_eq_zero (fun j hj => (hr j hj).2),sub_zero]
    exact sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos (ha j hj) (hr j hj).1
  rw [show u-v = u-w-(v-w) by abel,lsrLossEq (u-w) (v-w)]
  change lsrLoss (u-w) ≤ _
  linarith only [e,lsrZero (v-w)]

noncomputable def fW : lsrV 3 := fun j => if j.val < 2 then 2*fSmall else 0

lemma fHat0 : lsrHat fSX univ fB lsrThreeQ fW := by
  have h : 0 < fSmall := lsrGaugePos fFullFace
  have ha (j : Fin 3) (_hj : j ∈ (univ : lsrA 3)) : 0 ≤ fW j := by
    unfold fW; split <;> positivity
  refine ⟨ha,?_,fProjection ha ?_⟩
  · ext j
    have hp : 0 < 2*fSmall := by positivity
    fin_cases j <;> norm_num [fB,fW,hp]
  · intro j hj
    rw [lsrDotSub,lsrEqual fFullFace hj]
    change fSmall - _ ≤ 0 ∧ _ * (fSmall - _) = 0
    fin_cases j <;> norm_num [lsrDot,lsrMix,fSX,lsrFlip,lsrScale,fSign,fW,lsrThreeX,lsrTwoX,
      lsrThreeC,Fin.sum_univ_succ] <;> ring_nf <;> solve | simp | linarith

lemma fHat1 : lsrHat lsrThreeX univ univ fG (lsrW univ fG) := by
  have h : 0 < lsrGauge univ fG := lsrGaugePos fFinalFace
  have hu (j : Fin 3) : 0 < lsrW univ fG j := by
    apply mul_pos h
    fin_cases j <;> norm_num [fG]
  have hn (j : Fin 3) (_hj : j ∈ (univ : lsrA 3)) := (hu j).le
  refine ⟨hn,?_,fProjection hn ?_⟩
  · ext j; simp [hu]
  · intro j _
    simp [lsrDir,lsrDot]

lemma fGauge : lsrGauge fB fH = 1/2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num [lsrGauge,fB,fH,h]

lemma fCC0 : lsrCC lsrThreeX lsrThreeY fQ 0 = lsrThreeC := lsrThreeCorr

lemma fCC1 : lsrCC lsrThreeX lsrThreeY fQ 1 = fCor := by
  change lsrCorr lsrThreeX (lsrThreeY-lsrFit lsrThreeX fMid) = fCor
  funext j
  fin_cases j <;> norm_num [lsrCorr,lsrDot,lsrThreeY,lsrFit,lsrMix,lsrThreeB,
    fMid,fCor,lsrThreeX,lsrTwoX,Fin.sum_univ_succ]

lemma fCC2 (j) : lsrCC lsrThreeX lsrThreeY fQ 2 j = 0 := by
  change lsrDot (lsrThreeX j) (lsrThreeY-lsrThreeY) = 0
  simp [lsrDot]

lemma fCorrPos (j) : lsrSigns fCor j = 1 := by
  norm_num [lsrSigns,lsrSign,fCor]

lemma fFlipPos : lsrFlip lsrThreeX (lsrSigns fCor) = lsrThreeX := by
  funext j i
  simp [lsrFlip,fCorrPos,lsrScale]

lemma fNext : lsrNext lsrThreeX lsrThreeC fB 1 fH (8/5) := by
  have q : lsrDot (lsrThreeX 2) (lsrStepDir lsrThreeX lsrThreeC fB fH) = -3/4 := by
    simp only [lsrStepDir,lsrDir,lsrW,fGauge]
    norm_num [lsrStepDir,lsrDir,lsrW,fGauge,lsrScale,lsrDot,lsrMix,lsrFlip,fSign,
      fH,fB,lsrThreeC,lsrThreeX,lsrTwoX,Fin.sum_univ_succ]
  left
  refine ⟨⟨2,by decide,by norm_num,1,abs_one,?_⟩,?_⟩
  · norm_num [q,fGauge,lsrThreeC]
  · rintro j t ⟨hj,ht,s,hs,_,e⟩
    have hj2 : j = 2 := by
      fin_cases j
      · exact False.elim (hj (by decide))
      · exact False.elim (hj (by decide))
      · rfl
    subst j
    rw [q,fGauge] at e
    rcases (abs_eq zero_le_one).mp hs with h|h
    · rw [e,h]; norm_num [lsrThreeC]
    · rw [e,h] at ht; norm_num [lsrThreeC] at ht

lemma fQStep0 :
    fMid = lsrRay 0 (8/5) (lsrDrift lsrThreeX lsrThreeY fQ 0) := by
  change fMid = lsrRay 0 (8/5) (lsrD (lsrSigns (lsrCC lsrThreeX lsrThreeY fQ 0)) fB fH)
  rw [fCC0]
  funext j
  simp only [lsrRay,Pi.add_apply,lsrScale,lsrD,lsrW,fGauge]
  fin_cases j <;> norm_num [lsrRay,lsrScale,fSign,fH,fB,lsrThreeC,fMid]

lemma fQStep1 :
    lsrThreeB = lsrRay fMid ((1/5)/fFinalG) (lsrDrift lsrThreeX lsrThreeY fQ 1) := by
  change lsrThreeB = lsrRay fMid ((1/5)/fFinalG)
    (lsrD (lsrSigns (lsrCC lsrThreeX lsrThreeY fQ 1)) univ fG)
  rw [fCC1]
  have h : 0 < fFinalG := lsrGaugePos fFinalFace
  funext j
  change lsrThreeB j = fMid j + (1/5)/fFinalG * lsrD (lsrSigns fCor) univ fG j
  rw [lsrD,ite_eq_left (mem_univ _),fCorrPos,one_mul]
  change _ = _ + (1/5)/fFinalG * (fFinalG * fG j)
  rw [← mul_assoc,div_mul_cancel₀ _ h.ne']
  fin_cases j <;> norm_num [lsrThreeB,fMid,fG]

lemma fStage : lsrRun .stage lsrThreeX lsrThreeY fQ := by
  have h1 : lsrSup (lsrCC lsrThreeX lsrThreeY fQ 1) (1/5) ∧
      univ = lsrActive (lsrCC lsrThreeX lsrThreeY fQ 1) (1/5) := by
    rw [fCC1]
    exact fAct (by decide) (by intro j; norm_num [fCor])
  have hi : lsrSup (lsrCC lsrThreeX lsrThreeY fQ 0) 1 ∧
      univ = lsrActive (lsrCC lsrThreeX lsrThreeY fQ 0) 1 := by
    rw [fCC0]
    exact fIni
  refine ⟨⟨rfl,⟨1,hi⟩,?_⟩,fCC2⟩
  intro j hj
  change j < 2 at hj
  have e : j = 0 ∨ j = 1 := by omega
  rcases e with rfl|rfl
  · refine ⟨⟨one_pos,hi.1,hi.2.le,?_,?_⟩,show (0:ℝ)<8/5 by norm_num,fQStep0,8/5,?_,
      Or.inl ⟨rfl,by simp,1/5,h1⟩⟩
    · rw [fCC0]; exact fPairFace
    · simp only [ite_true]
      refine ⟨lsrThreeQ,fW,?_⟩
      rw [fCC0]
      exact ⟨fFullFace,fHat0⟩
    · rw [fCC0]; exact fNext
  · have hg : 0 < fFinalG := lsrGaugePos fFinalFace
    refine ⟨⟨show (0:ℝ) < 1/5 by norm_num,h1.1,h1.2.le,?_,?_⟩,
      div_pos (by norm_num : (0:ℝ) < 1/5) hg,fQStep1,(1/5)/fFinalG,?_,
      Or.inl ⟨rfl,by simp,0,?_⟩⟩
    · rw [fCC1,fFlipPos]; exact fFinalFace
    · simp only [ite_true]
      refine ⟨fG,lsrW univ fG,?_⟩
      rw [fCC1,fFlipPos]
      exact ⟨fFinalFace,fHat1⟩
    · exact Or.inr ⟨fun i _ h => h.1 (mem_univ i),rfl⟩
    · exact fAct (by decide) (fun i => by rw [show 1+1=2 by rfl,fCC2,abs_zero])

lemma fDiff : ¬lsrSamePath lsrThreeX lsrThreeY fP fQ := by
  intro h
  have q : lsrAlong lsrThreeX lsrThreeY fQ fMid :=
    Or.inr ⟨0,by decide,8/5,⟨by norm_num,le_rfl⟩, fQStep0⟩
  rcases (h fMid).mpr q with e|⟨k,hk,t,_,ht⟩
  · have e2 := congrFun e 2
    change fMid 2 = lsrThreeB 2 at e2
    norm_num [fMid,lsrThreeB] at e2
  · change k < 1 at hk
    obtain rfl : k = 0 := by omega
    change fMid = lsrRay 0 t (lsrD (lsrSigns (lsrCorr lsrThreeX
      (lsrThreeY-lsrFit lsrThreeX 0))) univ lsrThreeQ) at ht
    rw [lsrThreeCorr] at ht
    have e0 := congrFun ht 0
    have e2 := congrFun ht 2
    norm_num [fMid,lsrRay,lsrScale,lsrD,fSign,lsrThreeC,lsrW,lsrThreeQ] at e0 e2
    grind

theorem solution : Audit.A4038.claim_26 := by
  refine ⟨?_,?_,prove_claim_41,6,3,lsrThreeX,lsrThreeY,fP,fQ,by decide,
    lsrThreeFull,lsrThreeCen,fOrd,fStage,fDiff⟩
  · intro n X y z P hx _ hz hr hl h0 h1
    exact fPlane hx hz hr hl h0 h1
  · intro n m X y P _ _ _ hr hl _ z hz
    exact fNonTerminal (i:=1) hr hl hz

end Sub.S11286
