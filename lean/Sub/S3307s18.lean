import Mathlib
import Audit.A3307
import Audit.A3307s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s18

open Filter Audit.A3307 Audit.A3307s18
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
  rw [eq]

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
    (f : ℕ+ → ℂ) : sn F f = besicovitchNorm Φ f := by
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
  have z : besicovitchSq Φ f = limsup y atTop := by
    unfold besicovitchSq
    rw [limsup_eq]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq,eventually_atTop,y,one_div]
  unfold besicovitchNorm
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
  change sn F f < ⊤ ↔ besicovitchNorm Φ f < ⊤
  rw [seminorm he]

private theorem inner_ok {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f u : ℕ+ → ℂ) : hasIP F f u ↔ InnerProdExists Φ f u := by
  let v := fun i => ((Φ i).card : ℂ)⁻¹ * ∑ n ∈ Φ i, f n * star (u n)
  have h : avr F (fun n => f n * star (u n)) = v ∘ e := by
    funext j
    change avr F _ j = v (e j)
    unfold avr v
    rw [he j,div_eq_mul_inv,mul_comm]
  unfold hasIP ip InnerProdExists
  apply exists_congr
  intro z
  rw [h,← tendsto_map'_iff,e.map_atTop]

private theorem fol_subseq {F B : W N} (hf : fol F) (hs : subW F B) : fol B := by
  rcases hs with ⟨r,hr,rfl⟩
  exact ⟨fun j => hf.1 _,fun m => (hf.2 m).comp hr.tendsto_atTop⟩

private theorem agree_iff {F H : Window ℕ+} {Φ Ψ : Wpos}
    (hf : matchesWin F Φ) (hh : matchesWin H Ψ) :
    aftW F H ↔ EventuallyAgreesWithSubseq Ψ Φ := by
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

private abbrev PosFamily :=
  (Φ : Wpos) → IsFolner Φ → Set (ℕ+ → ℂ)
private abbrev NatFamily := W N → Set (CF N)
private def corresponds (P : NatFamily) (U : PosFamily) : Prop :=
  ∀ {F Φ}, matchesWin F Φ → ∀ h : IsFolner Φ, P F = U Φ h

private theorem up_family {P : NatFamily} {U : PosFamily} (hu : corresponds P U)
    (h : family P) : IsProjectionFamily U := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro Φ hΦ
    have ha := goDown Φ
    rw [← hu ha hΦ]
    obtain ⟨h0,h1,h2,h3⟩ := (h _ ((folner ha).mpr hΦ)).1
    exact ⟨fun {g} hg => (Lmatch ha g).mp (h1 g hg), h0,h2,h3⟩
  · intro Φ hΦ
    have ha := goDown Φ
    rw [← hu ha hΦ]
    have t := (h _ ((folner ha).mpr hΦ)).2
    exact ⟨t.1,t.2.1⟩
  · intro Φ hΦ
    have ha := goDown Φ
    rw [← hu ha hΦ]
    intro u hu' v hv
    exact (inner_ok ha u v).mp ((h _ ((folner ha).mpr hΦ)).2.2.2.1 u hu' v hv)
  · intro Φ hΦ
    have ha := goDown Φ
    rw [← hu ha hΦ]
    exact (h _ ((folner ha).mpr hΦ)).2.2.2.2.1
  · intro Φ hΦ
    have ha := goDown Φ
    rw [← hu ha hΦ]
    intro f hf hs
    apply (h _ ((folner ha).mpr hΦ)).2.2.2.2.2.1 f ((Lmatch ha f).mpr hf)
    intro ε hε
    obtain ⟨g,hg,w⟩ := hs ε hε
    exact ⟨g,hg,by rw [seminorm ha]; exact w⟩
  · intro Φ Ψ hΦ hΨ hs
    have ha := goDown Φ
    have hb := goDown Ψ
    rw [← hu ha hΦ, ← hu hb hΨ]
    exact (h _ ((folner ha).mpr hΦ)).2.2.2.2.2.2 _
      ((folner hb).mpr hΨ) ((agree_iff ha hb).mpr hs)

private theorem down_family {P : NatFamily} {U : PosFamily} (hu : corresponds P U)
    (h : IsProjectionFamily U) : family P := by
  intro F hF
  have he := goUp F
  have hΦ := (folner he).mp hF
  rw [hu he hΦ]
  obtain ⟨hsub,h0,hadd,hsm⟩ := h.1 _ hΦ
  have h1 := h.2.1 _ hΦ
  refine ⟨⟨h0, fun u hu => (Lmatch he u).mpr (hsub hu), hadd, hsm⟩,
    h1.1, h1.2, ?_, h.2.2.2.1 _ hΦ, ?_, ?_⟩
  · intro u ha v hb
    exact (inner_ok he u v).mpr (h.2.2.1 _ hΦ u ha v hb)
  · intro f hf hs
    apply h.2.2.2.2.1 _ hΦ f ((Lmatch he f).mp hf)
    intro ε hε
    obtain ⟨g,hg,w⟩ := hs ε hε
    rw [seminorm he] at w
    exact ⟨g,hg,w⟩
  · intro D hD hs
    have he' := goUp D
    have hΨ := (folner he').mp hD
    rw [hu he' hΨ]
    exact h.2.2.2.2.2 _ _ hΦ hΨ ((agree_iff he he').mp hs)

theorem solution : Audit.A3307.claim_18 ↔ Audit.A3307s18.claim_1 := by
  classical
  constructor
  · intro h U hU Φ hΦ f hf
    let P : NatFamily := fun F => if hh : natWin F then U (F ∘ e.symm) ((folner (goUp F)).mp hh) else ∅
    have hu : corresponds P U := by
      intro F Z hm hz
      have he : F ∘ e.symm = Z := by
        funext i
        change F _ = Z i
        rw [hm _,OrderIso.apply_symm_apply]
      subst Z
      unfold P
      rw [dif_pos ((folner hm).mpr hz)]
    have hφ := (folner (goDown Φ)).mpr hΦ
    obtain ⟨B,hB,hb⟩ := h P (down_family hu hU) _ hφ f ((Lmatch (goDown Φ) f).mpr hf)
    have hw := goUp B
    have hy := (folner hw).mp (fol_subseq hφ hB)
    refine ⟨_,hy,(subseq_iff (goDown Φ) hw).mp hB,?_⟩
    rw [← hu hw hy]
    intro u hv
    exact (inner_ok hw f u).mp (hb u hv)
  · intro h P hP F hF f hf
    let U : PosFamily := fun Φ _ => P (Φ ∘ e)
    have hu : corresponds P U := by
      intro G Z hm _
      exact congrArg P (funext hm)
    have hw := goUp F
    obtain ⟨Ψ,hΨ,hs,ht⟩ := h U (up_family hu hP) _ ((folner hw).mp hF)
      f ((Lmatch hw f).mp hf)
    have hy := goDown Ψ
    refine ⟨Ψ ∘ e,(subseq_iff hw hy).mpr hs,?_⟩
    rw [hu hy hΨ]
    intro u hv
    exact (inner_ok hy f u).mpr (ht u hv)

end Sub.S3307s18
