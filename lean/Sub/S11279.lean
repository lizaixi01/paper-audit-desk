import Audit.A4038
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11279

open Audit.A4038 Finset Filter Topology MeasureTheory
open scoped Classical
variable {n m : ℕ} {X : lsrX n m} {y z : lsrV n} {P : lsrTrack n m}
  {k i : ℕ} {A : lsrA m} {C : ℝ} {b g c : lsrV m}

noncomputable def pcFit (X : lsrX n m) : lsrV m →L[ℝ] lsrV n :=
  LinearMap.toContinuousLinearMap {
    toFun := lsrFit X
    map_add' := fun a b => by
      ext i
      simp [lsrFit,lsrMix,add_mul,sum_add_distrib]
    map_smul' := fun t a => by
      ext i
      simp [lsrFit,lsrMix,Finset.mul_sum,mul_assoc] }

noncomputable def pcCor (X : lsrX n m) : lsrV n →L[ℝ] lsrV m :=
  LinearMap.toContinuousLinearMap {
    toFun := lsrCorr X
    map_add' := fun a b => by
      ext i
      simp [lsrCorr,lsrDot,mul_add,sum_add_distrib]
    map_smul' := fun t a => by
      ext i
      simp [lsrCorr,lsrDot,Finset.mul_sum,mul_left_comm] }

lemma pcInject (hx : lsrDesign X) :
    Function.Injective (fun b => pcCor X (pcFit X b)) := by
  intro b a h
  have hz : pcCor X (pcFit X (b-a)) = 0 := by rw [map_sub,map_sub]; exact sub_eq_zero.mpr h
  have hh : lsrLoss (lsrFit X (b-a)) = 0 := by
    rw [lsrLoss,lsrFit,lsrDotMix]
    exact sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (congrFun hz j))
  have he : lsrMix X univ (b-a) = lsrMix X univ 0 :=
    (lsrLossZero _ hh).trans (map_zero (pcFit X)).symm
  exact sub_eq_zero.mp (funext fun j => hx.2.2 _ _ _ he j (mem_univ j))

noncomputable def pcInv (hx : lsrDesign X) : lsrV m →L[ℝ] lsrV m :=
  LinearMap.toContinuousLinearMap
    (LinearEquiv.ofInjectiveEndo ((pcCor X).comp (pcFit X)).toLinearMap (pcInject hx)).symm.toLinearMap

lemma pcLeft (hx : lsrDesign X) (v : lsrV m) :
    pcInv hx (pcCor X (pcFit X v)) = v :=
  (LinearEquiv.ofInjectiveEndo ((pcCor X).comp (pcFit X)).toLinearMap (pcInject hx)).symm_apply_apply v

lemma pcRight (hx : lsrDesign X) (v : lsrV m) :
    pcCor X (pcFit X (pcInv hx v)) = v :=
  (LinearEquiv.ofInjectiveEndo ((pcCor X).comp (pcFit X)).toLinearMap (pcInject hx)).apply_symm_apply v

lemma pcStrict (hx : lsrDesign X) (hp : lsrPC X) (s : lsrV m)
    (hs : ∀ j, |s j| = 1) (i : Fin m) : 0 < s i * pcInv hx s i := by
  let a := fun j => s j * pcInv hx s j
  have hsq (j) : s j * s j = 1 := by rw [←sq,←sq_abs,hs,one_pow]
  have he : lsrMix (lsrFlip X s) univ a = pcFit X (pcInv hx s) := by
    ext l
    change (∑ j, a j * (s j * X j l)) = ∑ j, pcInv hx s j * X j l
    refine sum_congr rfl fun j _ => ?_
    unfold a
    linear_combination (pcInv hx s j * X j l) * hsq j
  have h : lsrFace (lsrFlip X s) univ a := by
    refine ⟨⟨i,mem_univ _⟩,fun j _ => ?_⟩
    rw [he,lsrFlip,lsrDotScale]
    change s j * pcCor X (pcFit X (pcInv hx s)) j = 1
    rw [pcRight,hsq]
  exact hp univ s a (fun j _ => hs j) h i (mem_univ _)

lemma pcRow (M : lsrV m →L[ℝ] lsrV m) (v : lsrV m) (i : Fin m) :
    M v i = ∑ j, v j * M (Pi.single j 1) i := by
  have h : ∑ j, v j • (Pi.single j 1 : lsrV m) = v := by
    ext l
    simp [Pi.single_apply]
  calc
    _ = M (∑ j, v j • (Pi.single j 1 : lsrV m)) i := by rw [h]
    _ = _ := by simp [map_sum]

lemma pcBound (hx : lsrDesign X) (hp : lsrPC X) :
    ∃ a : ℝ, 0 < a ∧ ∀ (v : lsrV m) (i : Fin m) (s : ℝ), |s| = 1 →
      s*v i = ‖v‖ → a*‖v‖ ≤ s*pcInv hx v i := by
  let M := pcInv hx
  let e := fun (i j : Fin m) => M (Pi.single j 1) i
  let w := fun (i j : Fin m) => if j = i then (1:ℝ) else if 0 ≤ e i j then -1 else 1
  have hw (i j) : |w i j| = 1 := by unfold w; split_ifs <;> simp
  have hpos (i) : 0 < M (w i) i := by
    have he : w i i = 1 := by simp [w]
    simpa only [he,one_mul] using pcStrict hx hp (w i) (hw i) i
  have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hx.1⟩,mem_univ _⟩
  obtain ⟨i₀,_,hmin⟩ := exists_min_image univ (fun i => M (w i) i) hn
  refine ⟨M (w i₀) i₀,hpos i₀,?_⟩
  intro v i s hs hi
  apply le_trans (mul_le_mul_of_nonneg_right (hmin i (mem_univ _)) (norm_nonneg v))
  change M (w i) i * ‖v‖ ≤ s * M v i
  rw [pcRow,pcRow M v,sum_mul,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  change w i j * e i j * ‖v‖ ≤ s * (v j * e i j)
  rw [←mul_assoc,mul_comm _ ‖v‖,←mul_assoc]
  by_cases he : j = i
  · subst j
    simp [w,hi]
  have hh : |s * v j| ≤ ‖v‖ := by
    rw [abs_mul,hs,one_mul,←Real.norm_eq_abs]
    exact norm_le_pi_norm v j
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  simp only [w,he,ite_false]
  split
  · rw [mul_neg_one]
    exact mul_le_mul_of_nonneg_right hl ‹0 ≤ e i j›
  · rw [mul_one]
    exact mul_le_mul_of_nonpos_right hu (le_of_not_ge ‹¬0 ≤ e i j›)

def pcSign (b c : lsrV m) (C : ℝ) :=
  ∀ j (s : ℝ), |s| = 1 → s*c j < C → s*b j ≤ 0

def pcOK (k : ℕ) (b c : lsrV m) (C : ℝ) :=
  0 ≤ C ∧ (∀ j, |c j| ≤ C) ∧ pcSign b c C ∧
    (lsrSupport b).card ≤ k ∧ (0 < C → k < (lsrActive c C).card)

lemma pcSigned {a C s : ℝ} (ha : |a| ≤ C) (hs : |s| = 1) : s*a ≤ C :=
  (le_abs_self _).trans (by rw [abs_mul,hs,one_mul];exact ha)

lemma pcNo {i : Fin m} (hc : ∀ j, |c j| ≤ C) (hb : pcSign b c C)
    (hi : i ∉ lsrActive c C) : b i = 0 := by
  have h : |c i| < C := lt_of_le_of_ne (hc i)
    (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))
  obtain ⟨s,hs,he⟩ := lsrSignedAbs (b i)
  exact abs_nonpos_iff.mp (he ▸ hb i s hs ((pcSigned le_rfl hs).trans_lt h))

lemma pcDist (hm : 0 < m) {C D : ℝ} {b b' c c' : lsrV m}
    (hb : pcOK k b c C) (hb' : pcOK k b' c' D)
    (h : ∀ (j : Fin m) s, |s| = 1 → s*(c-c') j = ‖c-c'‖ → s*(b-b') j < 0) :
    ‖c-c'‖ ≤ max (C-D) (D-C) := by
  have hmax : ∃ j, |(c-c') j| = ‖c-c'‖ := by
    have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => ‖(c-c') j‖) hu
    refine ⟨j,?_⟩
    rw [←Real.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm (c-c') j)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => hj i (mem_univ _))
  obtain ⟨j,hj⟩ := hmax
  obtain ⟨s,hs,he⟩ := lsrSignedAbs ((c-c') j)
  have hlt := h j s hs (he.trans hj)
  have hsg := he.trans hj
  rw [Pi.sub_apply,mul_sub] at hlt hsg
  have h1 := pcSigned (hb.2.1 j) (show |-s| = 1 by rwa [abs_neg])
  have h2 := pcSigned (hb'.2.1 j) hs
  by_contra! hn
  have hh := max_lt_iff.mp hn
  have h5 := pcSigned (hb.2.1 j) hs
  have h6 := pcSigned (hb'.2.1 j) (show |-s| = 1 by rwa [abs_neg])
  have h3 : -s * c j < C := by linarith
  have h4 : s * c' j < D := by linarith
  linarith [hb.2.2.1 j (-s) (by rwa [abs_neg]) h3,hb'.2.2.1 j s hs h4]

lemma pcSat {C D : ℝ} {b b' c c' : lsrV m}
    (hb : pcOK k b c C) (hb' : pcOK k b' c' D)
    (hd : ‖c-c'‖ ≤ C-D) (hp : 0 < ‖c-c'‖)
    (h : ∀ (j : Fin m) s, |s| = 1 → s*(c-c') j = ‖c-c'‖ → s*(b-b') j < 0) : False := by
  have hC : 0 < C := by linarith [hb'.1]
  have hsub : lsrActive c C ⊆ lsrSupport b' := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    obtain ⟨s,hs,he⟩ := lsrSignedAbs (c j)
    have he' : s*(c-c') j = ‖c-c'‖ := by
      apply le_antisymm (pcSigned (by rw [←Real.norm_eq_abs]; exact norm_le_pi_norm (c-c') j) hs)
      rw [Pi.sub_apply,mul_sub]
      linarith [pcSigned (hb'.2.1 j) hs]
    have h1 := h j s hs he'
    have h2 := hb.2.2.1 j (-s) (by rwa [abs_neg]) (by linarith)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro hz
    rw [Pi.sub_apply,hz,sub_zero] at h1
    linarith
  exact (not_lt.mpr ((card_le_card hsub).trans hb'.2.2.2.1)) (hb.2.2.2.2 hC)

lemma pcNoGap (hm : 0 < m) {C D : ℝ} {b b' c c' : lsrV m}
    (hb : pcOK k b c C) (hb' : pcOK k b' c' D)
    (hp : 0 < ‖c-c'‖)
    (h : ∀ (j : Fin m) s, |s| = 1 → s*(c-c') j = ‖c-c'‖ → s*(b-b') j < 0) : False := by
  rcases le_max_iff.mp (pcDist hm hb hb' h) with h1|h2
  · exact pcSat hb hb' h1 hp h
  · rw [norm_sub_rev] at h2 hp
    refine pcSat hb' hb h2 hp ?_
    intro j s hs he
    rw [norm_sub_rev,Pi.sub_apply] at he
    have hh := h j (-s) (by rwa [abs_neg]) (by rw [Pi.sub_apply];linarith)
    rw [Pi.sub_apply] at hh ⊢
    linarith

lemma pcRate (hx : lsrDesign X) (hp : lsrPC X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y z : lsrV n) (b b' : lsrV m) (k : ℕ) (C D : ℝ),
      pcOK k b (lsrCorr X (y-lsrFit X b)) C →
      pcOK k b' (lsrCorr X (z-lsrFit X b')) D →
      ‖lsrFit X b-lsrFit X b'‖ ≤ K*‖y-z‖ := by
  obtain ⟨a,ha,hab⟩ := pcBound hx hp
  let N := pcInv hx
  let M := N.comp (pcCor X)
  refine ⟨‖pcFit X‖*(‖M‖+‖N‖*(‖M‖/a)),by positivity,?_⟩
  intro y z b b' k C D hb hb'
  let c := pcCor X (y-pcFit X b)
  let d := pcCor X (z-pcFit X b')
  have he : b-b' = M (y-z) - N (c-d) := by
    change _ = pcInv hx (pcCor X (y-z)) - pcInv hx (pcCor X (y-pcFit X b)-pcCor X (z-pcFit X b'))
    rw [←map_sub (pcCor X),←map_sub,←map_sub,show y-z-(y-pcFit X b-(z-pcFit X b')) =
      pcFit X (b-b') by rw [map_sub];abel,pcLeft]
  have hc : ‖c-d‖ ≤ ‖M‖/a*‖y-z‖ := by
    by_contra! hh
    have hu : 0 < ‖c-d‖ := lt_of_le_of_lt (by positivity) hh
    refine pcNoGap hx.1 hb hb' hu ?_
    intro j s hs hj
    have h1 := hab (c-d) j s hs hj
    have h2 : s*M (y-z) j ≤ ‖M‖*‖y-z‖ :=
      (pcSigned (by rw [←Real.norm_eq_abs];exact norm_le_pi_norm _ _) hs).trans (M.le_opNorm _)
    rw [div_mul_eq_mul_div] at hh
    rw [he,Pi.sub_apply,mul_sub]
    change s * M (y-z) j - s * pcInv hx (c-d) j < 0
    linarith [(div_lt_iff₀ ha).mp hh]
  change ‖pcFit X b - pcFit X b'‖ ≤ _
  rw [←map_sub,he]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [mul_assoc,add_mul,mul_assoc ‖N‖]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (M.le_opNorm _) ((N.le_opNorm _).trans ?_))) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)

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

lemma pcAdvance (hp : lsrPC X) (hr : lsrRun .ordinary X y P) (hi : i < P.L)
    (hs : pcSign (P.b i) (lsrCC X y P i) (P.C i)) :
    ∃ D, lsrSup (lsrCC X y P (i+1)) D ∧ pcSign (P.b (i+1)) (lsrCC X y P (i+1)) D ∧
      (lsrSupport (P.b (i+1))).card ≤ (P.A i).card ∧
      (0 < D → (P.A i).card < (lsrActive (lsrCC X y P (i+1)) D).card) := by
  obtain ⟨hc,he,hb,hn⟩ := pcStart hr hi
  obtain ⟨ht,heq,_⟩ := (hr.1.2.2 i hi).2
  let c := lsrCC X y P i
  let c' := lsrCC X y P (i+1)
  have he' (j) : c' j = c j - P.t i * lsrDot (X j) (lsrStepDir X c (P.A i) (P.g i)) := by
    change lsrDot (X j) (y-lsrFit X (P.b (i+1))) = _
    rw [heq,lsrFitRay,lsrRay,sub_add_eq_sub_sub,lsrDotSub,lsrDotScaleR,lsrDrift,he,lsrFitD]
    rfl
  obtain ⟨hd,hsup,hact,hcard⟩ := pcEnd hc hn hb ht he'
  have hzero (j) (hj : j ∉ P.A i) : P.b (i+1) j = 0 := by
    have h : P.b i j = 0 := pcNo hc.2.1.1 hs (by rwa [←hc.2.2])
    rw [heq]
    simp [lsrRay,lsrScale,lsrDrift,lsrD,he,hj,h]
  refine ⟨_,hsup,?_,card_le_card ?_,hcard⟩
  · intro j s hs' hh
    by_cases hj : j ∈ P.A i
    · have hsj : |lsrSign (c j)| = 1 := lsrFaceSign hb hj
      have heq' : s = -lsrSign (c j) := by
        have hne : s ≠ lsrSign (c j) := fun h => by
          rw [h] at hh
          exact hh.ne (hact j hj)
        rcases (abs_eq zero_le_one).mp hs' with h|h <;>
          rcases (abs_eq zero_le_one).mp hsj with h'|h' <;> first | linarith | exact (hne (by linarith)).elim
      have hm : |c j| = P.C i := (mem_filter.mp (show j ∈ lsrActive c (P.C i) by
        change j ∈ lsrActive (lsrCC X y P i) _
        rwa [←hc.2.2])).2
      have h1 : s*c j < P.C i := by rw [heq',neg_mul,rrSignDot,hm]; linarith [hc.1]
      have h2 : s*lsrSigns c j = -1 := by
        rw [heq',lsrSigns,neg_mul,←sq,←sq_abs,hsj,one_pow]
      have hg := hp _ _ _ (fun _ h => lsrFaceSign hb h) hb j hj
      have h3 : 0 < lsrW (P.A i) (P.g i) j := mul_pos (lsrGaugePos hb) hg
      rw [heq,lsrRay,Pi.add_apply,lsrScale,lsrDrift,he,lsrD,ite_eq_left hj,mul_add,
        mul_left_comm s (P.t i),←mul_assoc s (lsrSigns c j),h2]
      nlinarith [hs j s hs' h1, mul_pos ht h3]
    rw [hzero _ hj,mul_zero]
  · intro j hj
    by_contra hn'
    exact (mem_filter.mp hj).2 (hzero j hn')

lemma pcState (hp : lsrPC X) (hr : lsrRun .ordinary X y P) (hi : i ≤ P.L) :
    ∃ C, lsrSup (lsrCC X y P i) C ∧ pcSign (P.b i) (lsrCC X y P i) C ∧
      (0 < i → (lsrSupport (P.b i)).card ≤ (P.A (i-1)).card ∧
        (0 < C → (P.A (i-1)).card < (lsrActive (lsrCC X y P i) C).card)) := by
  induction i with
  | zero =>
    obtain ⟨C,h,_⟩ := hr.1.2.1
    exact ⟨C,h,fun j s _ _ => by simp [hr.1.1],fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ i ih =>
    obtain ⟨C,hc,hs,_⟩ := ih (Nat.le_of_succ_le hi)
    rw [lsrSupUnique hc (pcStart hr hi).1.2.1] at hs
    obtain ⟨D,hd,hs',he⟩ := pcAdvance hp hr hi hs
    exact ⟨D,hd,hs',fun _ => he⟩

lemma pcRise (hp : lsrPC X) (hr : lsrRun .ordinary X y P)
    {j : ℕ} (h : i ≤ j) (hj : j < P.L) : (P.A i).card ≤ (P.A j).card := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have h0 := (pcStart hr hj).1
    obtain ⟨C,hc,_,hh⟩ := pcState hp hr hj.le
    rw [lsrSupUnique hc h0.2.1] at hh
    exact (ih (Nat.lt_of_succ_lt hj)).trans ((hh (Nat.succ_pos j)).2 h0.1 |>.le.trans
      (by rw [h0.2.2]))

lemma pcChosen (hp : lsrPC X) (hr : lsrRun .ordinary X y P) (k : ℕ) :
    ∃ C, pcOK k (P.b (lsrCut P k)) (lsrCC X y P (lsrCut P k)) C := by
  let L := (range P.L).filter fun i => (P.A i).card ≤ k
  let a := L.card
  have ha : a ≤ P.L := (card_filter_le _ _).trans_eq (card_range _)
  have hm (j) : j ∈ L ↔ j < a := by
    constructor
    · intro h
      obtain ⟨hj,hk⟩ := mem_filter.mp h
      have hj' := mem_range.mp hj
      have hh : range (j+1) ⊆ L := by
        intro i hi
        have h := Nat.le_of_lt_succ (mem_range.mp hi)
        exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt hj'),(pcRise hp hr h hj').trans hk⟩
      exact Nat.lt_of_succ_le ((card_range _).symm.le.trans (card_le_card hh))
    · intro h
      have hj := h.trans_le ha
      refine mem_filter.mpr ⟨mem_range.mpr hj,?_⟩
      by_contra! h'
      have hl : L ⊆ range j := by
        intro i hi
        obtain ⟨hi,hk⟩ := mem_filter.mp hi
        apply mem_range.mpr
        by_contra! hn
        exact (not_lt.mpr ((pcRise hp hr hn (mem_range.mp hi)).trans hk)) h'
      exact (not_lt.mpr ((card_le_card hl).trans_eq (card_range _))) h
  obtain ⟨C,hs,hb,ht⟩ := pcState hp hr ha
  obtain ⟨j,hj⟩ := hs.2
  refine ⟨C,(abs_nonneg _).trans_eq hj,hs.1,hb,?_,?_⟩
  · by_cases h : 0 < a
    · exact (ht h).1.trans (mem_filter.mp ((hm _).mpr (Nat.sub_lt h zero_lt_one))).2
    change (lsrSupport (P.b a)).card ≤ k
    rw [Nat.eq_zero_of_not_pos h,hr.1.1]
    simp [lsrSupport]
  · intro h
    have he : a < P.L := by
      rcases ha.eq_or_lt with e|e
      · rw [e] at hj
        change |lsrCorr X (y-lsrFit X (P.b P.L)) j| = C at hj
        rw [hr.2 j,abs_zero] at hj
        exact (h.ne hj).elim
      exact e
    have ha' := (pcStart hr he).1
    have hv : C = P.C a := lsrSupUnique hs ha'.2.1
    change k < (lsrActive (lsrCC X y P a) C).card
    rw [hv,←ha'.2.2]
    exact lt_of_not_ge fun h' =>
      (lt_irrefl a) ((hm a).mp (mem_filter.mpr ⟨mem_range.mpr he,h'⟩))

lemma pcLipschitz (hx : lsrDesign X) (hp : lsrPC X)
    {f : lsrV n → lsrV n} (hf : lsrEstimator X k f) :
    ∃ K : NNReal, LipschitzWith K f := by
  obtain ⟨K,hK,hl⟩ := pcRate hx hp
  refine ⟨⟨K,hK⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  obtain ⟨P,hP,l,el,ep⟩ := hf y
  obtain ⟨Q,hQ,r,er,eq⟩ := hf z
  change l = lsrCut P k at el
  change r = lsrCut Q k at er
  obtain ⟨C,hc⟩ := pcChosen hp hP k
  obtain ⟨D,hd⟩ := pcChosen hp hQ k
  rw [dist_eq_norm,dist_eq_norm,ep,eq,el,er]
  exact hl _ _ _ _ _ C D hc hd

lemma pcAbsolute {f : lsrV n → ℝ} {K : NNReal} (hf : LipschitzWith K f) :
    lsrAcl f := by
  intro i
  let g := fun y : lsrV n => fun t : ℝ => f (lsrRay y t (lsrBasis n i))
  have h (y : lsrV n) : LipschitzWith K (g y) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    refine (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [dist_eq_norm,dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    by_cases hj : i = j
    · subst j
      simp [lsrRay,lsrScale,lsrBasis]
    · simp [lsrRay,lsrScale,lsrBasis,hj]
  have hc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    apply hf.continuous.comp
    unfold lsrRay lsrScale
    fun_prop
  have hm : Measurable (lsrDiag f i) :=
    (measurable_deriv_with_param hc).comp (measurable_id.prodMk measurable_const)
  refine ⟨Filter.Eventually.of_forall fun y s t =>
    (h y).lipschitzOnWith.absolutelyContinuousOnInterval,locallyIntegrable_iff.mpr ?_⟩
  intro S hS
  refine IntegrableOn.of_bound hS.measure_lt_top hm.aestronglyMeasurable K ?_
  refine Filter.Eventually.of_forall fun y => ?_
  change ‖deriv (g y) 0‖ ≤ (K:ℝ)
  by_cases hd : DifferentiableAt ℝ (g y) 0
  · exact hd.hasDerivAt.le_of_lipschitz (h y)
  rw [deriv_zero_of_not_differentiableAt hd,norm_zero]
  exact K.2

theorem solution : Audit.A4038.claim_7 := by
  intro n m X hx hp k _ f hf
  obtain ⟨K,h⟩ := pcLipschitz hx hp hf
  refine ⟨h.continuous,fun j => pcAbsolute (K:=K) ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [dist_eq_norm,dist_eq_norm]
  exact (norm_le_pi_norm (f y-f z) j).trans (h.norm_sub_le y z)

end Sub.S11279
