import Mathlib
import Audit.A2739
import Audit.A2739s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s9

open scoped NNReal ENNReal
open MeasureTheory
open Audit.A2739
open Audit.A2739s9

universe u v

private noncomputable abbrev realLift : RCLike (ULift.{v} ℝ) := by
  classical
  letI : NormedField (ULift.{v} ℝ) :=
    { dist_eq := fun x y => NormedField.dist_eq x.down y.down
      norm_mul := fun x y => norm_mul x.down y.down }
  letI : DenselyNormedField (ULift.{v} ℝ) :=
    { lt_norm_lt := by
        intro x y hx h
        obtain ⟨a,ha⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx h
        exact ⟨ULift.up a, ha⟩ }
  letI : StarRing (ULift.{v} ℝ) := {
    star := id
    star_involutive := fun _ => rfl
    star_mul := fun x y => mul_comm x y
    star_add := fun _ _ => rfl }
  let r : ULift.{v} ℝ →+ ℝ := ⟨⟨ULift.down,rfl⟩, fun x y => rfl⟩
  exact {
    re := r
    im := 0
    I := 0
    I_re_ax := rfl
    I_mul_I_ax := Or.inl rfl
    re_add_im_ax := fun z => by rw [mul_zero, add_zero]; rfl
    ofReal_re_ax := fun _ => rfl
    ofReal_im_ax := fun _ => rfl
    mul_re_ax := fun z w => by simp only [AddMonoidHom.zero_apply, mul_zero, sub_zero]; rfl
    mul_im_ax := fun z w => by simp
    conj_re_ax := fun _ => rfl
    conj_im_ax := fun _ => by simp
    conj_I_ax := by simp
    norm_sq_eq_def_ax := fun z => by
      change ‖z.down‖ ^ 2 = z.down * z.down + (0:ℝ) * 0
      rw [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, sq]
    mul_im_I_ax := fun _ => by simp
    le_iff_re_im := by intro z w; exact (and_iff_left (show (0:ℝ) = 0 from rfl)).symm }

private theorem transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ g x)
    (test : ∀ ν : Measure (ULift.{u} ℝ), Integrable ULift.down ν →
      0 ≤ ∫ x, |x.down| ∂ν) : 0 ≤ ∫ x, g x ∂μ := by
  by_cases hg : Integrable g μ
  · let p : Ω → ULift.{u} ℝ := fun x => ULift.up (g x)
    have hm : AEMeasurable p μ := measurable_up.comp_aemeasurable hg.aemeasurable
    have hi : Integrable ULift.down (μ.map p) :=
      (integrable_map_measure measurable_down.aestronglyMeasurable hm).2 hg
    have h := test (μ.map p) hi
    rw [integral_map hm measurable_down.abs.aestronglyMeasurable] at h
    exact h.trans_eq (integral_congr_ae (hp.mono fun t ht => abs_of_nonneg ht))
  · rw [integral_undef hg]

private theorem sqrtMem {K : Type v} [RCLike K] {ν : Measure (ULift.{u} ℝ)}
    (hi : Integrable ULift.down ν) :
    MemLp (fun t : ULift.{u} ℝ => (↑(Real.sqrt |t.down|) : K)) 2 ν := by
  have hm : Measurable (fun t : ULift.{u} ℝ => (↑(Real.sqrt |t.down|) : K)) :=
    RCLike.continuous_ofReal.measurable.comp measurable_down.abs.sqrt
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simpa only [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (abs_nonneg _)] using hi.abs

private theorem prodSq {K : Type v} [RCLike K] (x : ℝ) :
    RCLike.re ((1 * (↑(Real.sqrt |x|) : K) - 0) *
    (star (0:K) - star (-1:K) * star (↑(Real.sqrt |x|) : K))) = |x| := by
  simp only [RCLike.star_def, map_zero, map_neg, map_one, RCLike.conj_ofReal,
    one_mul, sub_zero, neg_one_mul, sub_neg_eq_add, zero_add,
    ← sq, ← RCLike.ofReal_pow, RCLike.ofReal_re, Real.sq_sqrt (abs_nonneg _)]

private theorem cond {K T : Type} [RCLike K] (a A : K) (f g : T → K) (t : T) :
    auditCond a A f g t =
      RCLike.re ((A * g t - f t) * (star (f t) - star a * star (g t))) := by
  simp [auditCond, RCLike.star_def]

-- Push the real integrand forward to its distribution; the original condition
-- realizes |t| by (-1,1,0,sqrt |t|). This transfers both full universe levels.
theorem solution : Audit.A2739.claim_9 ↔ Audit.A2739s9.claim_1.{u,v} := by
  constructor
  · intro H T m μ ρ hρ hp K k A a f g hf hg h
    apply transfer.{0} μ _ (h.mono fun x hx => mul_nonneg hx (hp x))
    intro ν hi
    let r := fun x : ULift.{0} ℝ => Real.sqrt |x.down|
    have hw : auditWeight ν 1 = ν := by
      unfold auditWeight
      simp only [Pi.one_apply, ENNReal.coe_one]
      exact withDensity_one
    have hg' : MemLp r 2 ν := sqrtMem (K := ℝ) hi
    have pos : ∀ᵐ x ∂ν, 0 ≤ auditCond (-1) 1 (0 : ULift.{0} ℝ → ℝ) r x := by
      filter_upwards with x
      rw [cond]
      exact (prodSq (K := ℝ) x.down).symm ▸ abs_nonneg _
    have z := H ℝ _ ν 1 measurable_const (-1) 1 0 r MemLp.zero (hw.symm ▸ hg') pos
    rw [hw] at z
    refine z.trans_eq (integral_congr_ae ?_)
    filter_upwards with x
    rw [cond]
    exact prodSq (K := ℝ) x.down
  · intro H K k T m μ w hw a A f g hf hg h
    have hp := (withDensity_absolutelyContinuous μ (fun t => ↑(w t))).ae_le h
    apply transfer.{u} (auditWeight μ w) _ hp
    intro ν hi
    letI : RCLike (ULift.{v} ℝ) := realLift
    let r := fun x : ULift.{u} ℝ => (↑(Real.sqrt |x.down|) : ULift.{v} ℝ)
    have hg' : MemLp r 2 ν := sqrtMem (K := ULift.{v} ℝ) hi
    have w1 : (ν.withDensity (fun _ => ENNReal.ofReal (1 : ℝ))) = ν := by
      simp only [ENNReal.ofReal_one]
      exact withDensity_one
    have z := H _ ν (fun _ => 1) measurable_const (fun _ => zero_le_one)
      (ULift.{v} ℝ) 1 (-1) 0 r MemLp.zero (by rwa [w1]) (by
        filter_upwards with x
        exact (abs_nonneg x.down).trans_eq (prodSq (K := ULift.{v} ℝ) x.down).symm)
    refine z.trans_eq (integral_congr_ae ?_)
    filter_upwards with x
    rw [mul_one]
    exact prodSq (K := ULift.{v} ℝ) x.down

end Sub.S2739s9
