import Mathlib
import Audit.A3307
import Audit.A3307s68

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3307s68

open Filter MeasureTheory Audit.A3307 Audit.A3307s68
open scoped Topology ENNReal

private abbrev e : ℕ ≃o ℕ+ := OrderIso.pnatIsoNat.symm
private abbrev Wpos := ℕ+ → Finset ℕ+
private def matchesWin (F : Window ℕ+) (Φ : Wpos) := ∀ i, F i = Φ (e i)

private theorem goUp (F : Window ℕ+) : matchesWin F (F ∘ e.symm) := by
  intro i
  simp only [Function.comp_apply, OrderIso.symm_apply_apply]

private theorem goDown (Φ : Wpos) : matchesWin (Φ ∘ e) Φ := fun _ => rfl

private theorem folner {F : Window ℕ+} {Φ : Wpos} (h : matchesWin F Φ) :
    natWin F ↔ isFolnerSeq Φ := by
  have pos : (∀ i, (F i).Nonempty) ↔ (∀ N, (Φ N).Nonempty) := by
    constructor
    · intro H j
      obtain ⟨i, rfl⟩ := e.surjective j
      exact h i ▸ H i
    · intro H i
      rw [h i]
      exact H (e i)
  unfold natWin isFolnerSeq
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

private def IsSubsequence (Ψ Φ : Wpos) : Prop :=
  ∃ σ : ℕ+ → ℕ+, StrictMono σ ∧ ∀ N : ℕ+, Ψ N = Φ (σ N)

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


private theorem ergodic_iff {F : Window ℕ+} {Φ : Wpos} (he : matchesWin F Φ) :
    ergodicLimit F ↔ pointwiseErgodicHolds Φ := by
  have conv (u : ℕ+ → ℂ) (y : ℂ) : Tendsto (avr F u) atTop (𝓝 y) ↔
      Tendsto (fun N => (∑ n ∈ Φ N, u n) / ((Φ N).card : ℂ)) atTop (𝓝 y) := by
    let a := fun N => (∑ n ∈ Φ N, u n) / ((Φ N).card : ℂ)
    have hp : avr F u = a ∘ e := by
      funext i
      unfold avr
      rw [he i]
      rfl
    rw [hp, ← tendsto_map'_iff, e.map_atTop]
  constructor
  · intro h Y ht hc hm hb μ hμ T hT u hu
    obtain ⟨g,hg,hfix,hlim⟩ := h Y μ T hT u hu
    exact ⟨g,hg,hfix,hlim.mono fun x hx => (conv (fun n => u (T^[n.val] x)) (g x)).mp hx⟩
  · intro h Y ht hc hm hb μ hμ T hT u hu
    obtain ⟨g,hg,hfix,hlim⟩ := h Y μ T hT u hu
    exact ⟨g,hg,hfix,hlim.mono fun x hx => (conv (fun n => u (T^[n.val] x)) (g x)).mpr hx⟩

theorem solution : Audit.A3307.claim_68 ↔ Audit.A3307s68.claim_1 := by
  constructor
  · rintro ⟨⟨F,hF,hf⟩,hs⟩
    have hm := goUp F
    refine ⟨⟨_,(folner hm).mp hF,mt (ergodic_iff hm).mpr hf⟩,?_⟩
    intro Φ hΦ
    have hd := goDown Φ
    obtain ⟨B,hb,he⟩ := hs _ ((folner hd).mpr hΦ)
    have hw := goUp B
    obtain ⟨r,hr,hr'⟩ := (subseq_iff hd hw).mp hb
    refine ⟨r,hr,?_⟩
    have ee : B ∘ e.symm = Φ ∘ r := funext hr'
    rw [← ee]
    exact (ergodic_iff hw).mp he
  · rintro ⟨⟨Φ,hΦ,hf⟩,hs⟩
    have hd := goDown Φ
    refine ⟨⟨_,(folner hd).mpr hΦ,mt (ergodic_iff hd).mp hf⟩,?_⟩
    intro F hF
    have hm := goUp F
    obtain ⟨r,hr,he⟩ := hs _ ((folner hm).mp hF)
    have hw := goDown ((F ∘ e.symm) ∘ r)
    exact ⟨_,(subseq_iff hm hw).mpr ⟨r,hr,fun _ => rfl⟩,(ergodic_iff hw).mpr he⟩

end Sub.S3307s68
