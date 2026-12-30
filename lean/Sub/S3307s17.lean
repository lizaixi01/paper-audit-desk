import Mathlib
import Audit.A3307
import Audit.A3307s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s17

open Filter Audit.A3307 Audit.A3307s17
open scoped Topology ENNReal

private abbrev e : ℕ ≃o ℕ+ := OrderIso.pnatIsoNat.symm
private abbrev Wpos := ℕ+ → Finset ℕ+
private def matchesWin (F : Window ℕ+) (Φ : Wpos) := ∀ i, F i = Φ (e i)

private theorem goUp (F : Window ℕ+) : matchesWin F (F ∘ e.symm) := by
  intro i
  simp only [Function.comp_apply, OrderIso.symm_apply_apply]

private theorem goDown (Φ : Wpos) : matchesWin (Φ ∘ e) Φ := fun _ => rfl

private theorem folner {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ) :
    natWin F ↔ IsFolner Φ := by
  have pos : (∀ i, (F i).Nonempty) ↔ (∀ N, (Φ N).Nonempty) := by
    constructor
    · intro H j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact h i ▸ H i
    · intro H i
      rw [h i]
      exact H (e i)
  unfold natWin IsFolner
  rw [pos]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro m
  let R := fun N => gapSet (Φ N) ((Φ N).image (· + m))
  have J : (fun n => gapSet (F n) ((F n).image (· + m))) = R ∘ e := by
    funext i
    rw [h i]
    rfl
  have deq : (fun a b : ℕ+ => Classical.propDecidable (a = b)) = instDecidableEqPNat :=
    Subsingleton.elim _ _
  have hh : stableShifts F (· + m) ↔ Tendsto R atTop (𝓝 0) := by
    have hj : Tendsto (fun n => gapSet (F n) ((F n).image (· + m))) atTop (𝓝 0) ↔ Tendsto R atTop (𝓝 0) := by
      rw [J, ← tendsto_map'_iff, e.map_atTop]
    unfold stableShifts
    rw [← deq] at hj
    exact hj
  rw [hh]
  have eq : R = fun N => let S := (Φ N).image (fun i => i + m)
                         (((S \ Φ N) ∪ (Φ N \ S)).card : ℝ) / ((Φ N).card : ℝ) := by
    funext N
    dsimp [R, gapSet]
    rw [← deq]
    letI : DecidableEq ℕ+ := fun a b => Classical.propDecidable (a = b)
    rw [Finset.union_comm]
  rw [eq] <;> rfl

private theorem subseq_iff {F H : Window ℕ+} {Φ Ψ : Wpos}
    (hf : matchesWin F Φ) (hh : matchesWin H Ψ) :
    subW F H ↔ IsSubsequence Ψ Φ := by
  constructor
  · rintro ⟨r,hr,h⟩
    refine ⟨e ∘ r ∘ e.symm, e.strictMono.comp (hr.comp e.symm.strictMono), ?_⟩
    intro N
    obtain ⟨n, rfl⟩ := e.surjective N
    simpa only [Function.comp_apply, OrderIso.symm_apply_apply] using
      (show Ψ (e n) = Φ (e (r n)) from (hh n).symm.trans
        ((congrFun h n).trans (hf (r n))))
  · rintro ⟨σ, hs, h⟩
    refine ⟨e.symm ∘ σ ∘ e, e.symm.strictMono.comp (hs.comp e.strictMono), ?_⟩
    funext i
    rw [hh i,h]
    simp only [Function.comp_apply]
    rw [hf _, OrderIso.apply_symm_apply]


private theorem seminorm {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f : ℕ+ → ℂ) : sn F f = besNorm Φ f := by
  let x := fun i => ENNReal.ofReal (energy F f i)
  let y := fun j => ENNReal.ofReal (((1 : ℝ) / ((Φ j).card : ℝ)) *
    ∑ n ∈ Φ j, ‖f n‖ ^ (2:ℕ))
  have h : Monotone (fun r : ℝ≥0∞ => r ^ (1/2:ℝ)) :=
    fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  have hp : x = y ∘ e := by
    funext i
    change ENNReal.ofReal (energy F f i) = y (e i)
    unfold energy avgR y
    rw [he i,one_div,div_eq_mul_inv,mul_comm]
  have z : besNormSq Φ f = limsup y atTop := by
    unfold besNormSq
    rw [limsup_eq]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq,eventually_atTop,y,one_div]
  unfold besNorm
  rw [z]
  change sn F f = (limsup y atTop) ^ (1 / 2 : ℝ)
  have hr : limsup x atTop = limsup y atTop := by rw [hp,limsup_comp,e.map_atTop]
  rw [← hr,h.map_limsup_of_continuousAt (F := atTop) x ENNReal.continuous_rpow_const.continuousAt]
  unfold sn
  congr 1
  funext i
  have H : 0 ≤ energy F f i := by unfold energy avgR; positivity
  exact (congrArg ENNReal.ofReal (Real.sqrt_eq_rpow _)).trans
    (ENNReal.ofReal_rpow_of_nonneg H (by norm_num : 0 ≤ (1/2:ℝ))).symm


private theorem Lmatch {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f : ℕ+ → ℂ) : inL F f ↔ f ∈ L2 Φ := by
  change sn F f < ⊤ ↔ besNorm Φ f < ⊤
  rw [seminorm he]

private theorem inner_ok {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f u : ℕ+ → ℂ) (c : ℂ) : ip F f u c ↔ HasInnerProd Φ f u c := by
  let v := fun i => ((Φ i).card : ℂ)⁻¹ * ∑ n ∈ Φ i, f n * star (u n)
  have h : avr F (fun n => f n * star (u n)) = v ∘ e := by
    funext j
    change avr F _ j = v (e j)
    unfold avr v
    rw [he j,div_eq_mul_inv,mul_comm]
  unfold ip HasInnerProd
  simp only [one_div]
  rw [h,← tendsto_map'_iff,e.map_atTop]

private theorem fol_subseq {F B : W N} (hf : fol F) (hs : subW F B) : fol B := by
  rcases hs with ⟨r,hr,rfl⟩
  exact ⟨fun j => hf.1 _,fun m => (hf.2 m).comp hr.tendsto_atTop⟩

private theorem agree_iff {F H : Window ℕ+} {Φ Ψ : Wpos}
    (hf : matchesWin F Φ) (hh : matchesWin H Ψ) :
    aftW F H ↔ EventuallyAgreesSubseq Ψ Φ := by
  constructor
  · rintro ⟨r, hr, hv⟩
    obtain ⟨m, hm⟩ := eventually_atTop.mp hv
    let W := F ∘ r
    refine ⟨W ∘ e.symm, (subseq_iff hf (goUp W)).mp ⟨r,hr,rfl⟩, e m, ?_⟩
    intro j hj
    obtain ⟨n,rfl⟩ := e.surjective j
    rw [← hh n,← goUp W n]
    exact hm n (e.le_iff_le.mp hj)
  · rintro ⟨Z,hz,j,hj⟩
    obtain ⟨r,hr,heq⟩ := (subseq_iff hf (goDown Z)).mpr hz
    refine ⟨r,hr,eventually_atTop.mpr ⟨e.symm j,?_⟩⟩
    intro i hi
    rw [hh i,hj _ (by simpa using e.monotone hi)]
    exact congrFun heq i

private theorem interval (f : ℕ+ → ℂ) (a b : ℝ) :
    withinI f a b ↔ ∀ n, ∃ x ∈ Set.Icc a b, f n = (x : ℂ) := by
  constructor
  · rintro ⟨hr,hb⟩ n
    exact ⟨(f n).re,hb n,Complex.ext rfl (hr n)⟩
  · intro h
    constructor
    · intro n
      obtain ⟨x,_,hx⟩ := h n
      exact (congrArg Complex.im hx).trans (Complex.ofReal_im x)
    · intro n
      obtain ⟨x,h',hx⟩ := h n
      rw [hx,Complex.ofReal_re]
      exact h'

private abbrev PF := Wpos → Set (ℕ+ → ℂ)
private abbrev NF := W N → Set (CF N)
private def matchesSets (P : NF) (U : PF) :=
  ∀ {F Φ}, matchesWin F Φ → P F = U Φ

private theorem fam_iff {P : NF} {U : PF} (h : matchesSets P U) :
    family P ↔ IsProjectionFamily U := by
  constructor
  · intro z Φ hΦ
    have hm := goDown Φ
    obtain ⟨⟨h0,h1,h2,h3⟩,hc,hcon,hinner,hmax,hcl,ha⟩ := z _ ((folner hm).mpr hΦ)
    rw [← h hm]
    refine ⟨fun {u} hu => (Lmatch hm u).mp (h1 u hu),h0,h2,h3,hc,hcon,?_,hmax,?_,?_⟩
    · intro u hu v hv
      exact (exists_congr (inner_ok hm u v)).mp (hinner u hu v hv)
    · intro f hf hh
      apply hcl f ((Lmatch hm f).mpr hf)
      intro ε hε
      obtain ⟨g,hg,w⟩ := hh ε hε
      exact ⟨g,hg,by rw [seminorm hm]; exact w⟩
    · intro Ψ hΨ hs
      have hn := goDown Ψ
      rw [← h hn]
      exact ha _ ((folner hn).mpr hΨ) ((agree_iff hm hn).mpr hs)
  · intro z F hF
    have hm := goUp F
    obtain ⟨h1,h0,h2,h3,hc,hcon,hinner,hmax,hcl,ha⟩ := z _ ((folner hm).mp hF)
    rw [h hm]
    refine ⟨⟨h0,fun u hu => (Lmatch hm u).mpr (h1 hu),h2,h3⟩,hc,hcon,?_,hmax,?_,?_⟩
    · intro u hu v hv
      exact (exists_congr (inner_ok hm u v)).mpr (hinner u hu v hv)
    · intro f hf hh
      apply hcl f ((Lmatch hm f).mp hf)
      intro ε hε
      obtain ⟨g,hg,w⟩ := hh ε hε
      exact ⟨g,hg,by rw [← seminorm hm]; exact w⟩
    · intro B hB hs
      have hn := goUp B
      rw [h hn]
      exact ha _ ((folner hn).mp hB) ((agree_iff hm hn).mp hs)

private theorem proj_iff {U : PF} {Φ : Wpos} {F : Window ℕ+} (hm : matchesWin F Φ)
    (f u : ℕ+ → ℂ) : projC F (U Φ) f u ↔
      u ∈ U Φ ∧ (f-u) ∈ projPerp U Φ ∧
      besNorm Φ (f-u) = sInf {d | ∃ g ∈ U Φ, d = besNorm Φ (f-g)} ∧
      (∀ a b : ℝ, (∀ n, ∃ x ∈ Set.Icc a b, f n = (x : ℂ)) →
        ∀ n, ∃ x ∈ Set.Icc a b, u n = (x : ℂ)) := by
  constructor
  · rintro ⟨⟨hl,ho⟩,⟨hu,hmin⟩,hi⟩
    refine ⟨hu,⟨(Lmatch hm _).mp hl,fun g hg => (inner_ok hm _ _ _).mp (ho g hg)⟩,?_,?_⟩
    · apply le_antisymm
      · apply le_sInf
        rintro _ ⟨g,hg,rfl⟩
        rw [← seminorm hm, ← seminorm hm]
        exact hmin g hg
      · exact sInf_le (show ∃ g ∈ U Φ, besNorm Φ (f-u) = besNorm Φ (f-g) from ⟨u,hu,rfl⟩)
    · intro a b ha
      obtain ⟨_,hab,_⟩ := ha 1
      exact (interval u a b).mp (hi a b (hab.1.trans hab.2) ((interval f a b).mpr ha))
  · rintro ⟨hu,⟨hl,ho⟩,hmin,hi⟩
    refine ⟨⟨(Lmatch hm _).mpr hl,fun g hg => (inner_ok hm _ _ _).mpr (ho g hg)⟩,
      ⟨hu,?_⟩,?_⟩
    · intro g hg
      rw [seminorm hm,seminorm hm,hmin]
      exact sInf_le (show ∃ w ∈ U Φ, besNorm Φ (f-g) = besNorm Φ (f-w) from ⟨g,hg,rfl⟩)
    · intro a b _ ha
      exact (interval u a b).mpr (hi a b ((interval f a b).mp ha))

theorem solution : Audit.A3307.claim_17 ↔ Audit.A3307s17.claim_1 := by
  constructor
  · intro h U hU Φ hΦ f hf
    let P : NF := fun F => U (F ∘ e.symm)
    have he : matchesSets P U := by
      intro F Z hm
      apply congrArg U
      funext i
      change F _ = Z i
      rw [hm _,OrderIso.apply_symm_apply]
    have hd := goDown Φ
    obtain ⟨B,u,hs,hu⟩ := h P ((fam_iff he).mpr hU) _ ((folner hd).mpr hΦ)
      f ((Lmatch hd f).mpr hf)
    have hw := goUp B
    refine ⟨_,(subseq_iff hd hw).mp hs,u,?_⟩
    exact (proj_iff (U:=U) hw f u).mp hu
  · intro h P hP F hF f hf
    let U : PF := fun Φ => P (Φ ∘ e)
    have he : matchesSets P U := by
      intro G Z hm
      exact congrArg P (funext hm)
    have hw := goUp F
    obtain ⟨Ψ,hs,u,hu⟩ := h U ((fam_iff he).mp hP) _ ((folner hw).mp hF)
      f ((Lmatch hw f).mp hf)
    have hy := goDown Ψ
    exact ⟨_,u,(subseq_iff hw hy).mpr hs,(proj_iff (U:=U) hy f u).mpr hu⟩

end Sub.S3307s17
