import Mathlib
import Audit.A3307
import Audit.A3307s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s14

open Filter Audit.A3307 Audit.A3307s14
open scoped Topology ENNReal

private abbrev e : ℕ ≃o ℕ+ := OrderIso.pnatIsoNat.symm
private abbrev Wpos := ℕ+ → Finset ℕ+
private def matchesWin (F : Window ℕ+) (Φ : Wpos) := ∀ i, F i = Φ (e i)

private theorem goUp (F : Window ℕ+) : matchesWin F (F ∘ e.symm) := by
  intro i
  simp only [Function.comp_apply, OrderIso.symm_apply_apply]

private theorem goDown (Φ : Wpos) : matchesWin (Φ ∘ e) Φ := fun _ => rfl

private theorem folner {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ) :
    natWin F ↔ IsFolnerSequence Φ := by
  have pos : (∀ i, (F i).Nonempty) ↔ (∀ N, (Φ N).Nonempty) := by
    constructor
    · intro H j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact h i ▸ H i
    · intro H i
      rw [h i]
      exact H (e i)
  unfold natWin IsFolnerSequence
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
    (f : ℕ+ → ℂ) : sn F f = besSeminorm Φ f := by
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
  change sn F f = (limsup y atTop) ^ (1 / 2 : ℝ)
  have hr : limsup x atTop = limsup y atTop := by rw [hp,limsup_comp,e.map_atTop]
  rw [← hr,h.map_limsup_of_continuousAt (F := atTop) x ENNReal.continuous_rpow_const.continuousAt]
  unfold sn
  congr 1
  funext i
  have H : 0 ≤ energy F f i := by unfold energy avgR; positivity
  exact (congrArg ENNReal.ofReal (Real.sqrt_eq_rpow _)).trans
    (ENNReal.ofReal_rpow_of_nonneg H (by norm_num : 0 ≤ (1/2:ℝ))).symm

private theorem expEq (θ : ℝ) (n : ℕ+) :
    chi θ n = Complex.exp (((2 * Real.pi * θ * ((n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold chi
  congr 1
  push_cast
  ring

private theorem scale (r : ℕ) (c : ℕ → ℂ) (θ : ℕ → ℝ) (n : ℕ+) :
    (∑ i : Fin r, c (i.val+1) * chi (θ (i.val+1)) n) =
    ∑ j ∈ Finset.Icc 1 r, c j *
      Complex.exp (((2 * Real.pi * θ j * ((n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  apply Finset.sum_bij (fun (i : Fin r) _ => i.val+1)
  · intro i _
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ hi
    exact Fin.ext (Nat.succ.inj hi)
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨⟨j-1,by omega⟩,Finset.mem_univ _,by dsimp; omega⟩
  · intro i _
    rw [expEq]

private theorem trig_eq (f : ℕ+ → ℂ) : trig f ↔ IsTrigPoly f := by
  constructor
  · rintro ⟨r,c,t,ht,hf⟩
    by_cases hr : 0 < r
    · let b : ℕ → ℂ := fun j => if h : j-1 < r then c ⟨j-1,h⟩ else 0
      let q : ℕ → ℝ := fun j => if h : j-1 < r then t ⟨j-1,h⟩ else 0
      refine ⟨⟨r,hr⟩,b,q,?_,?_⟩
      · intro j hj
        dsimp [q]
        split
        · exact ht _
        · exact ⟨le_rfl,zero_lt_one⟩
      · intro n
        change f n = ∑ j ∈ Finset.Icc 1 r, b j *
          Complex.exp (((2 * Real.pi * q j * ((n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
        rw [← scale, hf n]
        apply Finset.sum_congr rfl
        intro i _
        simp [b,q,i.isLt]
    · have h0 : r = 0 := by omega
      subst r
      refine ⟨1,fun _ => 0,fun _ => 0, fun _ _ => ⟨le_rfl,zero_lt_one⟩,?_⟩
      intro n
      rw [hf]
      simp
  · rintro ⟨J,c,t,ht,hf⟩
    refine ⟨J.val,fun i => c (i.val+1),fun i => t (i.val+1),?_,?_⟩
    · intro i
      exact ht _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    · intro n
      exact (hf n).trans (scale J.val c t n).symm

private theorem Lmatch {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f : ℕ+ → ℂ) : inL F f ↔ InL2 Φ f := by
  unfold inL InL2
  rw [seminorm he]

private theorem Bmatch {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f : ℕ+ → ℂ) : f ∈ bes F ↔ IsBesicovitch Φ f := by
  change nearC {g | trig g} F f ↔ _
  unfold nearC IsBesicovitch
  simp only [Set.mem_ofPred_eq,trig_eq,seminorm he]

private theorem Amatch {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f : ℕ+ → ℂ) : anti F f ↔ IsBesicovitchPerp Φ f := by
  unfold anti IsBesicovitchPerp
  rw [Lmatch he]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro θ
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  let R := fun j => ((1 : ℂ) / ((Φ j).card : ℂ)) * ∑ n ∈ Φ j,
    f n * Complex.exp (((2 * Real.pi * ((n : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hv : avr F (fun n => f n * chi θ n) = R ∘ e := by
    funext i
    change avr F _ i = R (e i)
    unfold avr R
    rw [he i,one_div,div_eq_mul_inv,mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    change f n * chi θ n = _
    rw [expEq, mul_right_comm (2 * Real.pi) θ]
  rw [hv,← tendsto_map'_iff,e.map_atTop]

private theorem minMatch {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ)
    (f v : ℕ+ → ℂ) (hv : v ∈ bes F) :
    minC F (bes F) f v ↔
      besSeminorm Φ (f-v) =
        sInf {d : ℝ≥0∞ | ∃ g, IsBesicovitch Φ g ∧ d = besSeminorm Φ (f-g)} := by
  constructor
  · intro h
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨g,hg,rfl⟩
      rw [← seminorm he,← seminorm he]
      exact h.2 _ ((Bmatch he g).mpr hg)
    · exact sInf_le ⟨v,(Bmatch he v).mp hv,rfl⟩
  · intro h
    refine ⟨hv,?_⟩
    intro g hg
    rw [seminorm he,seminorm he,h]
    exact sInf_le ⟨g,(Bmatch he g).mp hg,rfl⟩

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

theorem solution : Audit.A3307.claim_14 ↔ Audit.A3307s14.claim_1 := by
  constructor
  · intro h Φ hΦ f hf
    have hd := goDown Φ
    obtain ⟨D,u,v,hD,hu,hv,ha,hm,hi⟩ := h _ ((folner hd).mpr hΦ) f ((Lmatch hd f).mpr hf)
    have hy := goUp D
    refine ⟨D ∘ e.symm, (subseq_iff hd hy).mp hD,u,v,(Bmatch hy u).mp hu,
      (Amatch hy v).mp hv,ha,(minMatch hy f u hu).mp hm,?_⟩
    intro a b ha
    obtain ⟨x,hx,_⟩ := ha 1
    exact (interval u a b).mp (hi a b (hx.1.trans hx.2) ((interval f a b).mpr ha))
  · intro h F hF f hf
    have hd := goUp F
    obtain ⟨D,hD,u,v,hu,hv,ha,hm,hi⟩ := h _ ((folner hd).mp hF) f ((Lmatch hd f).mp hf)
    have hy := goDown D
    have bu := (Bmatch hy u).mpr hu
    refine ⟨D ∘ e,u,v,(subseq_iff hd hy).mpr hD,bu,(Amatch hy v).mpr hv,ha,
      (minMatch hy f u bu).mpr hm,?_⟩
    intro a b _ ha
    exact (interval u a b).mpr (hi a b ((interval f a b).mp ha))

end Sub.S3307s14
